(* Copyright (C) 2026 kichikuou <KichikuouChrome@gmail.com>
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, see <http://gnu.org/licenses/>.
 *)

(* The code generator of AIN v11 and v12.

   An expression is compiled in one of four ways, by what its consumer
   needs:

   - value: the value. An object is borrowed or owned (Ownership).
   - lvalue: an object without a copy, or the location of a scalar.
   - location: the page and the slot of a variable, a member, or an element.
   - owned value: the value, with a copy of a borrowed object.

   A temporary variable (DummyRef) holds a new object or a reference that a
   consumer takes as a reference. The temporaries are released at the end of
   the full expression. The array of an array literal is released at the end
   of the block. *)

open Common
open Base
open Jaf
open Bytecode
open CompileError

let var_index (v : variable) = Option.value_exn v.index
let fun_index (f : fundecl) = Option.value_exn f.index

(* The number of slots of the parameters of [f]. *)
let param_slots (f : fundecl) = List.sum (module Int) f.params ~f:variable_slots

(* A value of two words: the location of a scalar, or an interface value. *)
let is_two_word_type = function IFace _ -> true | t -> is_ref_scalar t

(* The type of the value that a slot of the type [t] refers to. The slot holds
   the location of that value if [indirect] is true. *)
let referent t =
  match t with
  | VarRef t -> (t, true)
  | Ref t when is_scalar t -> (t, true)
  | t -> (t, false)

let element_type (t : jaf_type) =
  match t with
  | Array t | Ref (Array t) -> t
  | String | Ref String -> Jaf.Int
  | _ -> compiler_bug ("subscript of " ^ jaf_type_to_string t) None

(* The lambdas that [visit] finds, except the ones in other lambdas. *)
let find_lambdas visit =
  let found = ref [] in
  let visitor =
    object
      inherit ivisitor as super

      method! visit_expression e =
        match e.node with
        | Lambda f ->
            (* The receiver of a method of a library is also the first
               argument, and is visited twice. *)
            if not (List.mem !found f ~equal:phys_equal) then
              found := f :: !found
        | _ -> super#visit_expression e
    end
  in
  visit visitor;
  List.rev !found

(* The lambdas in a function body. *)
let lambdas_of_body (stmts : statement list) =
  find_lambdas (fun v -> List.iter stmts ~f:v#visit_statement)

(* The lambdas in the expressions of a statement, except the ones in its
   substatements. *)
let lambdas_of_statement (stmt : statement) =
  let exprs =
    match stmt.node with
    | Declarations ds ->
        List.concat_map ds.vars ~f:(fun v ->
            v.array_dim @ Option.to_list v.initval)
    | Expression e
    | Return (Some e)
    | Jumps e
    | If (e, _, _)
    | While (e, _)
    | DoWhile (e, _)
    | Switch (e, _)
    | Case e ->
        [ e ]
    | ForEach fe -> [ fe.container ]
    | For (_, test, inc, _) -> Option.to_list test @ Option.to_list inc
    | RefAssign (a, b) | ObjSwap (a, b) -> [ a; b ]
    | EmptyStatement | Compound _ | Label _ | Goto _ | Continue | Break
    | Default
    | Return None
    | Jump _ | Message _ ->
        []
  in
  find_lambdas (fun v -> List.iter exprs ~f:v#visit_expression)

(* The accessor or the hook [kind] of the property or event [p]. *)
let accessor (p : property) kind node =
  match find_accessor p kind with
  | Some a -> a.func
  | None ->
      compiler_bug
        (Printf.sprintf "no %s accessor of %s"
           (accessor_kind_to_string kind)
           p.name)
        (Some node)

(* The type of the value that the set accessor of [p] takes. *)
let setter_type (p : property) node =
  match (accessor p Set node).params with
  | [ v ] -> v.type_spec.ty
  | _ -> compiler_bug "set accessor without one parameter" (Some node)

(* True if an assignment to [p] by the set accessor leaves an owned object:
   a copy of a string, or in AIN v12, the copy of an object that the set
   accessor of a property declared without "ref" takes. *)
let setter_leaves_owned ~is_v12 (p : property) node =
  match setter_type p node with
  | String -> true
  | Ref t -> is_v12 && Ownership.is_object_type t
  | _ -> false

(* The instruction that assigns the contents of an object to an object. The
   instruction leaves the right-hand side. *)
let object_assign_instruction (t : jaf_type) =
  match t with
  | String -> Some S_ASSIGN
  | Struct _ -> Some SR_ASSIGN
  | Array _ -> Some X_SET
  | Delegate _ -> Some DG_ASSIGN
  | _ -> None

(* The ways of compiling the body of a "?." chain: its value, its lvalue,
   or the location of the member variable that the chain assigns to. *)
type chain_mode = ChainValue | ChainLvalue | ChainLocation

(* True if the code of [e] leaves a value and a mark of NULL: a "?." chain,
   or "a ?? b" of two such expressions. *)
let rec is_marked (e : expression) =
  match e.node with
  | NullCond _ -> true
  | NullCoalesce (a, b) -> is_marked a && is_marked b
  | _ -> false

(* The body of the chain whose value a marked expression leaves when its
   first chain has a value. *)
let rec marked_body (e : expression) =
  match e.node with
  | NullCond (_, b) -> b
  | NullCoalesce (a, _) -> marked_body a
  | _ -> e

(* True if [e] is a temporary variable or a member variable that holds the
   location of a scalar. *)
let is_scalar_location (e : expression) =
  match e.node with
  | DummyRef (v, _) | Member (_, _, ClassVariable v) ->
      is_ref_scalar v.type_spec.ty
  | _ -> false

(* A lambda in a method takes the object of the method. *)
let belongs_to_class (f : fundecl) =
  Option.is_some f.class_name && not f.is_static

class jaf_compiler ctx debug_info =
  object (self)
    inherit CodeWriter.code_writer ctx debug_info
    val is_v12 = ctx.version >= 1200

    (* The temporary variables that hold objects in the current full
       expression, newest first. *)
    val mutable temporaries : variable list = []

    (* True while an auto-implemented accessor is compiled. *)
    val mutable in_auto_accessor = false

    (* --- variables --- *)

    method private local_ref i =
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction1 PUSH i

    method private global_ref i =
      self#write_instruction0 PUSHGLOBALPAGE;
      self#write_instruction1 PUSH i

    (* Releases the object of a local variable, and makes the variable
       NULL. *)
    method private local_delete i =
      if is_v12 then (
        self#local_ref i;
        self#write_instruction0 DUP2;
        self#write_instruction0 REF;
        self#write_instruction0 DELETE;
        self#write_instruction1 PUSH (-1);
        self#write_instruction0 ASSIGN;
        self#write_instruction0 POP)
      else self#write_instruction1 SH_LOCALDELETE i

    (* Makes a new object of the struct [s] in a local variable. *)
    method private local_create i s =
      if is_v12 then (
        self#local_ref i;
        self#write_instruction0 DUP2;
        self#write_instruction0 REF;
        self#write_instruction0 DELETE;
        self#write_instruction0 DUP2;
        self#write_instruction2 NEW s (-1);
        self#write_instruction0 ASSIGN;
        self#write_instruction0 POP;
        self#write_instruction0 POP;
        self#write_instruction0 POP)
      else (
        self#write_instruction1 SH_LOCALDELETE i;
        self#write_instruction2 SH_LOCALCREATE i s)

    (* Releases the object of a local variable before the variable takes a
       new object. *)
    method private local_release i =
      self#local_ref i;
      self#write_instruction0 REF;
      self#write_instruction0 (if is_v12 then DELETE else CHECKUDO)

    method compile_delete_var (v : variable) =
      match v.type_spec.ty with
      | Array t ->
          self#local_ref (var_index v);
          self#write_instruction0 REF;
          self#compile_array_call "Free" t
      | Ref _ | Struct _ | IFace _ -> self#local_delete (var_index v)
      | _ -> ()

    method private release_temporaries =
      List.iter temporaries ~f:(fun v -> self#local_delete (var_index v));
      temporaries <- []

    (* --- HLL Array --- *)

    (* The functions of Array that the code calls, with the number of their
       arguments including self. *)
    method private array_function name =
      let nr_args =
        match name with
        | "Free" | "Numof" -> 1
        | "PushBack" -> 2
        | "Alloc" -> 5
        | _ -> compiler_bug ("Array." ^ name) None
      in
      let not_found () =
        compile_error
          (Printf.sprintf "Array.%s with %d arguments is not found" name nr_args)
          (ASTType { ty = Void; location = current_location })
      in
      match Hashtbl.find ctx.libraries "Array" with
      | None -> not_found ()
      | Some lib -> (
          match
            List.find (Hashtbl.find_multi lib.functions name) ~f:(fun f ->
                List.length f.params = nr_args)
          with
          | Some f -> (Option.value_exn lib.index, fun_index f)
          | None -> not_found ())

    (* Calls a function of Array for an array with elements of the type [t].
       The arguments are on the stack. *)
    method private compile_array_call name t =
      let lib, f = self#array_function name in
      self#write_instruction3 CALLHLL lib f
        (Ain.Type.int_of_data_type (Ain.version ctx.ain) (jaf_to_ain_type t))

    (* --- locations --- *)

    (* The type of the slot of a variable, a member, or an element. The
       variable of "var x = C(e)" or "e is C x" holds an interface value that
       refers to an object of the class C. *)
    method private slot_type (e : expression) =
      match e.node with
      | Ident (_, (LocalVariable v | GlobalVariable v | CapturedVariable (_, v)))
      | Member (_, _, ClassVariable v) -> (
          match v.type_spec.ty with
          | Struct (name, i) when v.is_cast_var -> IFace (name, i)
          | t -> t)
      | Subscript (a, _) -> element_type a.ty
      | _ -> compiler_bug "not a variable" (Some (ASTExpression e))

    (** location: the page and the slot. *)
    method compile_location (e : expression) =
      match e.node with
      | Ident (_, LocalVariable v) -> self#local_ref (var_index v)
      | Ident (_, GlobalVariable v) -> self#global_ref (var_index v)
      | Member (obj, _, ClassVariable v) ->
          self#compile_lvalue obj;
          self#write_instruction1 PUSH (var_index v)
      | Subscript (a, i) -> (
          self#compile_lvalue a;
          self#compile_value i;
          (* An element of an array of interfaces takes two slots. *)
          match element_type a.ty with
          | IFace _ ->
              self#write_instruction1 PUSH 2;
              self#write_instruction0 MUL
          | _ -> ())
      | Ident (_, CapturedVariable (depth, v)) ->
          (* The local page of the function that declares the variable. *)
          self#write_instruction0 PUSHLOCALPAGE;
          for _ = 1 to depth do
            self#write_instruction0 X_GETENV
          done;
          self#write_instruction1 PUSH (var_index v)
      | _ -> compiler_bug "not a variable" (Some (ASTExpression e))

    method private compile_variable_lvalue (e : expression) =
      let t, indirect = referent (self#slot_type e) in
      self#compile_location e;
      if indirect then self#write_instruction0 REFREF;
      match t with
      | IFace _ when not (is_two_word_type e.ty) ->
          (* The object of the variable of "var x = C(e)" *)
          self#write_instruction0 REFREF;
          self#write_instruction0 POP
      | _ -> if Ownership.holds_object t then self#write_instruction0 REF

    method private compile_variable_value (e : expression) =
      let t, indirect = referent (self#slot_type e) in
      self#compile_location e;
      if indirect then self#write_instruction0 REFREF;
      match t with
      | IFace _ ->
          self#write_instruction0 REFREF;
          if not (is_two_word_type e.ty) then self#write_instruction0 POP
      | _ -> self#write_instruction0 REF

    (* --- interfaces --- *)

    (* The offset of the methods of the interface [iface] in the vtable of the
       class [class_name]. *)
    method private interface_offset class_name iface node =
      match
        List.find (Hashtbl.find_exn ctx.structs class_name).interfaces
          ~f:(fun (i, _) -> i.index = iface)
      with
      | Some (_, offset) -> offset
      | None ->
          compiler_bug (class_name ^ " does not implement the interface") node

    (* Replaces the interface value on the stack with its object and the
       function of the method [f] of the interface [iface], which the vtable
       of the object has at the offset of the interface value plus the
       position of [f] in the interface. *)
    method private compile_virtual_method iface (f : fundecl) node =
      let position =
        List.find_mapi (Hashtbl.find_exn ctx.structs iface).vtable
          ~f:(fun k e ->
            if Option.equal Int.equal (entry_fundecl e).index f.index then
              Some k
            else None)
      in
      match position with
      | Some k ->
          self#write_instruction0 DUP_U2;
          self#write_instruction1 PUSH 0;
          self#write_instruction0 REF;
          self#write_instruction0 SWAP;
          self#write_instruction1 PUSH k;
          self#write_instruction0 ADD;
          self#write_instruction0 REF
      | None -> compiler_bug (f.name ^ " is not a method of " ^ iface) node

    (* The interface value [obj] and the function of its method [f]. *)
    method private compile_interface_method (obj : expression) (f : fundecl)
        node =
      match obj.ty with
      | IFace (iface, _) ->
          self#compile_value obj;
          self#compile_virtual_method iface f node
      | _ -> compiler_bug "not an interface reference" node

    (* The object of the interface value of [e]: the first slot of a
       variable, or the first word of a value. *)
    method private compile_interface_object (e : expression) =
      match e.node with
      | Ident _ | Member (_, _, ClassVariable _) | Subscript _ ->
          self#compile_lvalue e;
          self#write_instruction0 REF
      | _ ->
          self#compile_value e;
          self#write_instruction0 POP

    (* X_ICAST leaves the value of the object of [e] as the class or the
       interface [s], and a flag that is -1 if the cast fails. The value is
       NULL if the cast fails. *)
    method private compile_interface_cast s (e : expression) =
      self#compile_interface_object e;
      self#write_instruction1 X_ICAST s

    (* The interface value of [rhs] for a variable of an interface type, or
       of "var x = e as C". An object of the class C has the offset 0. *)
    method private compile_interface_value (rhs : expression) =
      match (rhs.node, rhs.ty) with
      | AsCast (({ ty = IFace _; _ } as a), { ty = Struct (_, s); _ }), _ ->
          self#compile_interface_cast s a;
          self#write_instruction0 POP
      | Null, _ ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0
      | _, IFace _ -> self#compile_value rhs
      | _ ->
          self#compile_lvalue rhs;
          self#write_instruction1 PUSH 0

    (* Makes the variable of two slots at the location on the stack hold the
       interface value of [rhs]. An assignment releases the old object after
       [rhs] is evaluated. *)
    method private compile_interface_assign ~is_init (rhs : expression) =
      self#write_instruction0 DUP2;
      self#write_instruction0 REF;
      if is_init then (
        self#write_instruction0 DELETE;
        self#compile_interface_value rhs)
      else (
        self#compile_interface_value rhs;
        self#write_instruction0 DUP_X2;
        self#write_instruction0 POP;
        self#write_instruction0 DUP_X2;
        self#write_instruction0 POP;
        self#write_instruction0 DELETE);
      self#write_instruction0 R_ASSIGN;
      self#write_instruction0 POP;
      (* The variable takes a reference to the object. *)
      self#write_instruction0 (match rhs.node with Null -> POP | _ -> SP_INC)

    (* --- the four ways of compiling an expression --- *)

    (** lvalue: an object without a copy, or the location of a scalar. A new
        object is the value of its expression. *)
    method compile_lvalue (e : expression) =
      match e.node with
      | Ident (_, (LocalVariable _ | GlobalVariable _ | CapturedVariable _))
      | Member (_, _, ClassVariable _)
      | Subscript _ ->
          self#compile_variable_lvalue e
      | This -> self#write_instruction0 PUSHSTRUCTPAGE
      | Null ->
          self#write_instruction1 PUSH (-1);
          if is_two_word_type e.ty then self#write_instruction1 PUSH 0
      | DummyRef (v, a) -> self#compile_temporary v a
      | RvalueRef a -> self#compile_lvalue a
      | ChainRoot -> ()
      | _ when is_marked e -> self#compile_chain_value ChainLvalue e
      | NullCoalesce (a, b) -> self#compile_coalesce ChainLvalue e a b
      | Ternary (c, a, b) -> self#compile_branches c a b ~f:self#compile_lvalue
      | Seq (a, b) ->
          self#compile_effect a;
          self#compile_lvalue b
      | _ -> self#compile_value e

    (** owned value: the value, with a copy of a borrowed object. *)
    method compile_owned (e : expression) =
      if is_marked e then self#compile_chain_value ~owned:true ChainValue e
      else (
        self#compile_value e;
        if Ownership.holds_object e.ty && Ownership.is_borrowed e then
          self#write_instruction0 A_REF)

    (** value: the value of the expression. *)
    method compile_value (e : expression) =
      let node = ASTExpression e in
      match e.node with
      | ConstInt i -> self#write_instruction1 PUSH i
      | ConstFloat f -> self#write_instruction1_float F_PUSH f
      | ConstChar s -> (
          match Sjis.char_code s with
          | Some c -> self#write_instruction1 PUSH c
          | None -> compile_error "Invalid character constant" node)
      | ConstString s -> self#write_instruction1 S_PUSH (self#add_string s)
      | Ident (_, (LocalVariable _ | GlobalVariable _ | CapturedVariable _))
      | Member (_, _, ClassVariable _) ->
          self#compile_variable_value e
      | Subscript (a, i) -> (
          match a.ty with
          | String | Ref String ->
              self#compile_lvalue a;
              self#compile_value i;
              self#write_instruction0 C_REF
          | _ -> self#compile_variable_value e)
      | Ident (_, EnumValue (enum, name)) ->
          self#write_instruction1 PUSH
            (List.Assoc.find_exn enum.values name ~equal:String.equal)
      | This -> self#write_instruction0 PUSHSTRUCTPAGE
      | Null -> (
          match e.ty with
          | Delegate _ -> self#write_instruction0 DG_NEW
          | _ -> self#compile_lvalue e)
      | Unary (op, a) -> self#compile_unary e op a
      | Binary (op, a, b) -> self#compile_binary e op a b
      | Assign (op, lhs, rhs) -> self#compile_assign e op lhs rhs
      | Seq (a, b) ->
          self#compile_effect a;
          self#compile_value b
      | Ternary (c, a, b) ->
          (* Both branches leave an owned object. *)
          let f =
            if Ownership.holds_object e.ty then self#compile_owned
            else self#compile_value
          in
          self#compile_branches c a b ~f
      | Cast (t, a) -> self#compile_cast e t a
      | AsCast (a, ts) -> self#compile_as_cast e ts.ty a
      | ToInterface a -> (
          (* The object and the offset of the methods of the interface *)
          match (a.ty, e.ty) with
          | (Struct (name, _) | Ref (Struct (name, _))), IFace (_, i) ->
              self#compile_lvalue a;
              self#write_instruction1 PUSH
                (self#interface_offset name i (Some node))
          | _ ->
              compiler_bug "invalid conversion to an interface reference"
                (Some node))
      | Call (callee, args, call_type) ->
          self#compile_call e callee args call_type
      | DummyRef (v, a) ->
          self#compile_temporary v a;
          (* A temporary that holds the location of a scalar gives its value
             where the expression is a value. *)
          if is_two_word_type v.type_spec.ty && not (is_two_word_type e.ty) then
            self#write_instruction0 REF
      | RvalueRef a -> self#compile_lvalue a
      | Ident (_, GlobalConstant _) | Member (_, _, ClassConst _) ->
          compiler_bug "constant not eliminated" (Some node)
      | New _ -> compiler_bug "new without a temporary" (Some node)
      | Ident
          ( _,
            ( UnresolvedIdent | FunctionName _ | TemplateName _ | HLLName _
            | System | BuiltinFunction _ ) )
      | Member
          ( _,
            _,
            ( UnresolvedMember | HLLFunction _ | SystemFunction _
            | BuiltinMethod _ | BuiltinHLL _ | MethodTemplate _ | EnumFunction _
              ) ) ->
          compiler_bug "not a value" (Some node)
      | Generic _ -> compiler_bug "template not instantiated" (Some node)
      | FuncAddr (_, Some f) -> self#write_instruction1 PUSH (fun_index f)
      | FuncAddr (_, None) -> compiler_bug "unresolved function" (Some node)
      | MemberAddr (_, v) -> self#write_instruction1 PUSH (var_index v)
      | Member (({ ty = IFace _; _ } as obj), _, ClassMethod f) ->
          self#compile_interface_method obj f (Some node)
      | Member (_, _, ClassMethod f) when f.is_static ->
          compiler_bug "static method with an object" (Some node)
      | Member (obj, _, ClassMethod f) ->
          (* A method value is the object and the function. *)
          self#compile_lvalue obj;
          self#write_instruction1 PUSH (fun_index f)
      | Lambda f ->
          if belongs_to_class f then self#write_instruction0 PUSHSTRUCTPAGE
          else self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (fun_index f)
      | Member (({ ty = IFace _; _ } as obj), _, ClassProperty p) ->
          self#compile_interface_method obj (accessor p Get node) (Some node);
          self#write_instruction1 CALLMETHOD 0
      | Member (obj, _, ClassProperty p) ->
          self#compile_lvalue obj;
          self#write_instruction1 PUSH (fun_index (accessor p Get node));
          self#write_instruction1 CALLMETHOD 0
      | ChainRoot -> ()
      | _ when is_marked e -> self#compile_chain_value ChainValue e
      | NullCoalesce (a, b) -> self#compile_coalesce ChainValue e a b
      | NullCond _ -> compiler_bug "unmarked chain" (Some node)
      | ArrayLiteral _ ->
          compiler_bug "array literal without a variable" (Some node)
      | CondDecl v -> self#compile_condition_declaration v

    (* c ? a : b, where [f] compiles the branches. *)
    method private compile_branches c a b ~f =
      self#compile_value c;
      let ifz_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      f a;
      let jump_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at ifz_addr current_address;
      f b;
      self#write_address_at jump_addr current_address

    (* The location of the variable [v] that holds the value of the option
       [o], or the location (-1, 0) if [o] has no value. *)
    method private compile_option_location (v : variable) (o : expression) =
      self#compile_value o;
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 EQUALE;
      let null_addr = current_address + 2 in
      self#write_instruction1 IFNZ 0;
      self#write_instruction0 PUSHLOCALPAGE;
      self#write_instruction0 SWAP;
      self#write_instruction1 PUSH (var_index v);
      self#write_instruction0 SWAP;
      self#write_instruction0 ASSIGN;
      self#write_instruction0 POP;
      self#local_ref (var_index v);
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at null_addr current_address;
      self#write_instruction0 POP;
      self#write_instruction1 PUSH (-1);
      self#write_instruction1 PUSH 0;
      self#write_address_at end_addr current_address

    (* The number of words of the value of [e]. A variable of a reference to a
       scalar gives the scalar. *)
    method private value_words (e : expression) =
      match e.ty with
      | Void -> 0
      | IFace _ | TyMethod _ | Option _ -> 2
      | t when is_ref_scalar t -> (
          match e.node with
          | Ident _ | Member _ | Subscript _ -> 1
          | Seq (_, b) -> self#value_words b
          | _ -> 2)
      | _ -> 1

    (* Evaluates [e] and discards its value. *)
    method private compile_effect (e : expression) =
      if is_marked e then (
        self#compile_marked ChainValue e;
        self#write_instruction0 POP;
        self#compile_discard_marked ChainValue e)
      else (
        self#compile_value e;
        self#compile_discard e)

    (** Discards the value of [e]. An owned object is released. *)
    method compile_discard (e : expression) =
      match e.node with
      | Assign
          ( EqAssign,
            {
              node =
                ( Member (_, _, ClassProperty p)
                | NullCond (_, { node = Member (_, _, ClassProperty p); _ }) );
              _;
            },
            _ ) ->
          (* The value that the set accessor takes. *)
          self#write_instruction0
            (if setter_leaves_owned ~is_v12 p (ASTExpression e) then DELETE
             else POP)
      | _ -> self#compile_discard_value e

    method private compile_discard_value (e : expression) =
      let is_owned_object =
        match e.node with
        | Assign
            ( _,
              ( ({
                   node = Ident _ | Member (_, _, ClassVariable _) | Subscript _;
                   _;
                 } as lhs)
              | {
                  node =
                    NullCond
                      (_, ({ node = Member (_, _, ClassVariable _); _ } as lhs));
                  _;
                } ),
              _ ) ->
            (* The assignment of an object leaves an owned object, also where
               the type of the assignment is void. *)
            Ownership.holds_object (fst (referent (self#slot_type lhs)))
        | _ -> Ownership.holds_object e.ty && not (Ownership.is_borrowed e)
      in
      if is_owned_object then self#write_instruction0 DELETE
      else
        for _ = 1 to self#value_words e do
          self#write_instruction0 POP
        done

    (* --- ?. and ?? --- *)

    (* The number of words of the value of the chain body [body] compiled in
       [mode]. *)
    method private chain_words mode (body : expression) =
      match (mode, body.node) with
      | ChainLocation, _ -> 2
      | _ when is_scalar_location body || is_two_word_type body.ty -> 2
      | ChainLvalue, (Ident _ | Member (_, _, ClassVariable _) | Subscript _)
        when not (Ownership.holds_object (fst (referent (self#slot_type body))))
        ->
          (* The lvalue of a scalar variable is its location. *)
          2
      | _ -> ( match body.ty with Void -> 0 | _ -> 1)

    (* The number of words of the value of a marked expression. *)
    method private marked_words mode (e : expression) =
      match e.node with
      | NullCond (_, body) -> self#chain_words mode body
      | NullCoalesce (a, _) -> self#marked_words mode a
      | _ -> compiler_bug "unmarked expression" (Some (ASTExpression e))

    (* The number of words of the value of [body] that the chain also checks
       for NULL, or 0. A NULL value makes the chain take its NULL path. *)
    method private checked_words mode (body : expression) =
      let stripped = match body.node with DummyRef (_, e) -> e | _ -> body in
      match (mode, stripped.node) with
      | _ when is_scalar_location body -> 2
      | ChainValue, Call (_, _, (FunctionCall f | MethodCall f)) -> (
          match f.return.ty with
          | IFace _ -> 2
          | Ref t when Ownership.is_object_type t -> 1
          | _ -> 0)
      | ChainValue, Member (_, _, ClassVariable v) -> (
          match v.type_spec.ty with
          | IFace _ -> 2
          | t when Ownership.holds_object t -> 1
          | _ -> 0)
      | _ -> 0

    method private compile_chain_body mode (body : expression) =
      match mode with
      | ChainLocation -> self#compile_location body
      | ChainLvalue -> self#compile_lvalue body
      | ChainValue when is_scalar_location body -> self#compile_lvalue body
      | ChainValue -> self#compile_value body

    (* Emits the check of the root of a chain, then [ok] in the path where
       the root is not NULL. [ok] leaves [words] words and the mark 0. The
       NULL path leaves [words] words of -1 and the mark -1. *)
    method private compile_null_check (root : expression) ~words ~ok =
      let node = ASTExpression root in
      let check ~pops ~head =
        self#write_instruction1 PUSH (-1);
        self#write_instruction0 EQUALE;
        let null_addr = current_address + 2 in
        self#write_instruction1 IFNZ 0;
        head ();
        ok ();
        let join_addr = current_address + 2 in
        self#write_instruction1 JUMP 0;
        self#write_address_at null_addr current_address;
        for _ = 1 to pops do
          self#write_instruction0 POP
        done;
        for _ = 0 to words do
          self#write_instruction1 PUSH (-1)
        done;
        self#write_address_at join_addr current_address
      in
      (* A variable is checked at its location. *)
      let check_variable (v : expression) =
        let t, indirect = referent (self#slot_type v) in
        self#compile_location v;
        if indirect then self#write_instruction0 REFREF;
        self#write_instruction0 DUP2;
        self#write_instruction0 REF;
        check ~pops:2 ~head:(fun () ->
            match t with
            | IFace _ ->
                self#write_instruction0 REFREF;
                (* The object of the variable of "var x = C(e)" *)
                if not (is_two_word_type v.ty) then self#write_instruction0 POP
            | _ -> self#write_instruction0 REF)
      in
      let is_variable (e : expression) =
        match e.node with
        | Ident (_, (LocalVariable _ | GlobalVariable _ | CapturedVariable _))
        | Member (_, _, ClassVariable _) ->
            true
        | Subscript (a, _) -> (
            match element_type a.ty with IFace _ -> true | _ -> false)
        | _ -> false
      in
      let check_root (r : expression) =
        match (r.node, r.ty) with
        | _ when is_variable r -> check_variable r
        | AsCast (({ ty = IFace _; _ } as a), { ty = t; _ }), _ ->
            (* The flag of X_ICAST tells whether the cast succeeds. *)
            let s =
              match t with
              | Struct (_, s) | IFace (_, s) -> s
              | _ ->
                  compiler_bug "invalid cast of an interface reference"
                    (Some node)
            in
            self#compile_interface_cast s a;
            check ~pops:2 ~head:(fun () ->
                match t with Struct _ -> self#write_instruction0 POP | _ -> ())
        | _, IFace _ ->
            self#compile_value r;
            self#write_instruction0 DUP_U2;
            check ~pops:2 ~head:ignore
        | _ ->
            self#compile_lvalue r;
            self#write_instruction0 DUP;
            check ~pops:1 ~head:ignore
      in
      match root.node with
      | NullCond (inner, m)
        when is_variable m || match m.ty with IFace _ -> true | _ -> false ->
          (* The value of the inner chain is checked in the path where the
             object of the inner chain is not NULL. *)
          self#compile_null_check inner ~words ~ok:(fun () -> check_root m)
      | _ -> check_root root

    (* root?.body. Leaves the value and the mark. If [owned], an object value
       is a new reference. *)
    method private compile_chain ?(owned = false) mode (root : expression)
        (body : expression) =
      let words = self#chain_words mode body in
      self#compile_null_check root ~words ~ok:(fun () ->
          self#compile_chain_body mode body;
          (* A_REF fails for NULL, so the copy is made after the check. *)
          let copy () =
            if
              owned
              && Ownership.holds_object body.ty
              && Ownership.is_borrowed body
            then self#write_instruction0 A_REF
          in
          match self#checked_words mode body with
          | 0 ->
              copy ();
              self#write_instruction1 PUSH 0
          | n ->
              self#write_instruction0 (if n = 2 then DUP_U2 else DUP);
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE;
              let null_addr = current_address + 2 in
              self#write_instruction1 IFNZ 0;
              copy ();
              self#write_instruction1 PUSH 0;
              let join_addr = current_address + 2 in
              self#write_instruction1 JUMP 0;
              self#write_address_at null_addr current_address;
              for _ = 1 to n do
                self#write_instruction0 POP
              done;
              for _ = 0 to n do
                self#write_instruction1 PUSH (-1)
              done;
              self#write_address_at join_addr current_address)

    (* Leaves the value and the mark of a marked expression. "a ?? b" of two
       marked expressions is NULL if both are NULL. *)
    method private compile_marked ?owned mode (e : expression) =
      match e.node with
      | NullCond (root, body) -> self#compile_chain ?owned mode root body
      | NullCoalesce (a, b) ->
          self#compile_marked ?owned mode a;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let some_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_discard_null mode a;
          self#compile_marked ?owned mode b;
          let end_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at some_addr current_address;
          self#write_instruction1 PUSH 0;
          self#write_address_at end_addr current_address
      | _ -> compiler_bug "unmarked expression" (Some (ASTExpression e))

    (* Discards the value of a marked expression, below which the mark is
       consumed. *)
    method private compile_discard_marked ?(owned = false) mode (e : expression)
        =
      let b = marked_body e in
      match self#marked_words mode e with
      | 0 -> ()
      | 1
        when Ownership.holds_object b.ty
             && (owned || not (Ownership.is_borrowed b))
             && not (Poly.equal mode ChainLocation) ->
          self#write_instruction0 DELETE
      | n ->
          for _ = 1 to n do
            self#write_instruction0 POP
          done

    (* Discards the value of a marked expression whose mark is -1. *)
    method private compile_discard_null mode (e : expression) =
      match self#marked_words mode e with
      | 0 -> ()
      | 1 when Ownership.holds_object (marked_body e).ty ->
          self#write_instruction0 DELETE
      | n ->
          for _ = 1 to n do
            self#write_instruction0 POP
          done

    (* The value of a marked expression, which is NULL if the mark is -1. *)
    method private compile_chain_value ?owned mode (e : expression) =
      let words = self#marked_words mode e in
      (* The chain of a property of an interface type of a class leaves the
         object and a placeholder. The get accessor is called after the
         check. *)
      let interface_property =
        let of_get (get : expression) =
          match get.node with
          | Member (obj, name, (ClassProperty _ as p))
            when not (is_two_word_type obj.ty) ->
              Some
                ( obj,
                  {
                    get with
                    node = Member ({ obj with node = ChainRoot }, name, p);
                  } )
          | _ -> None
        in
        match (mode, e.node) with
        | ChainValue, NullCond (root, ({ ty = IFace _; _ } as body)) -> (
            match body.node with
            | DummyRef (v, get) ->
                Option.map (of_get get) ~f:(fun (obj, get) ->
                    (root, obj, { body with node = DummyRef (v, get) }))
            | _ ->
                Option.map (of_get body) ~f:(fun (obj, get) -> (root, obj, get))
            )
        | _ -> None
      in
      (match interface_property with
      | Some (root, obj, _) ->
          self#compile_null_check root ~words ~ok:(fun () ->
              self#compile_lvalue obj;
              self#write_instruction1 PUSH 0;
              self#write_instruction1 PUSH 0)
      | None -> self#compile_marked ?owned mode e);
      self#write_instruction1 PUSH (-1);
      self#write_instruction0 EQUALE;
      let null_addr = current_address + 2 in
      self#write_instruction1 IFNZ 0;
      (match interface_property with
      | Some (_, _, get) ->
          self#write_instruction0 POP;
          self#compile_value get
      | None -> ());
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at null_addr current_address;
      self#write_instruction0 POP;
      if words = 2 then (
        self#write_instruction0 POP;
        self#write_instruction1 PUSH (-1);
        self#write_instruction1 PUSH 0)
      else self#write_instruction1 PUSH (-1);
      self#write_address_at end_addr current_address

    (* a ?? b, where [a] is not marked or [b] is not marked. *)
    method private compile_coalesce mode (e : expression) (a : expression)
        (b : expression) =
      let node = ASTExpression e in
      (* The default value takes the form of the value of [a]. *)
      let default ~location =
        if location then self#compile_lvalue b
        else
          match (b.node, e.ty) with
          | (Null, _ | _, Ref _) when is_v12 -> self#compile_lvalue b
          | _ when not (Ownership.is_borrowed a) -> self#compile_owned b
          | _ -> self#compile_value b
      in
      let skip_default ~test ~discard ~location =
        test ();
        let end_addr = current_address + 2 in
        self#write_instruction1 IFZ 0;
        discard ();
        default ~location;
        self#write_address_at end_addr current_address;
        (* The value of a scalar is read from its location. *)
        if location && Poly.equal mode ChainValue && not (is_ref_scalar e.ty)
        then self#write_instruction0 REF
      in
      let pops n () =
        for _ = 1 to n do
          self#write_instruction0 POP
        done
      in
      match a.ty with
      | _
        when is_marked a
             && (match b.node with Null -> true | _ -> false)
             && is_ref_scalar e.ty ->
          (* The chain that refers to a scalar member, or NULL. *)
          self#compile_chain_value ChainLvalue a
      | _ when is_marked a ->
          (* The chain also checks its value. *)
          let a_mode = ChainValue in
          let location = self#marked_words a_mode a = 2 in
          skip_default ~location
            ~test:(fun () ->
              self#compile_marked a_mode a;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE)
            ~discard:(fun () -> self#compile_discard_null a_mode a)
      | Option _ when is_ref_scalar e.ty -> (
          match a.node with
          | DummyRef (v, o) -> self#compile_option_location v o
          | _ -> compiler_bug "option without a temporary" (Some node))
      | Option _ ->
          (* The value and the mark of the option *)
          self#compile_value a;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let end_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#compile_value b;
          self#write_address_at end_addr current_address
      | IFace _ ->
          (* The object of the interface value is checked. *)
          self#compile_value a;
          self#write_instruction0 DUP_U2;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let end_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#compile_interface_value b;
          self#write_address_at end_addr current_address
      | _ when is_scalar_location a || is_ref_scalar a.ty ->
          skip_default ~location:true
            ~test:(fun () ->
              self#compile_lvalue a;
              self#write_instruction0 DUP_U2;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0 EQUALE)
            ~discard:(pops 2)
      | _ ->
          self#compile_lvalue a;
          self#write_instruction0 DUP;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 EQUALE;
          let end_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#write_instruction0 POP;
          self#compile_lvalue b;
          self#write_address_at end_addr current_address

    (* root?.body op= rhs. Both paths leave the value of the assignment. *)
    method private compile_null_cond_assign ?(discard = false) (e : expression)
        op (root : expression) (body : expression) (rhs : expression) =
      let node = ASTExpression e in
      let in_both_paths ~test ~assign ~pops ~null_value =
        test ();
        self#write_instruction1 PUSH (-1);
        self#write_instruction0 EQUALE;
        let null_addr = current_address + 2 in
        self#write_instruction1 IFNZ 0;
        assign ();
        if discard then self#compile_discard e;
        let end_addr = current_address + 2 in
        self#write_instruction1 JUMP 0;
        self#write_address_at null_addr current_address;
        for _ = 1 to pops do
          self#write_instruction0 POP
        done;
        null_value ();
        if discard then self#compile_discard e;
        self#write_address_at end_addr current_address
      in
      match body.node with
      | Member (obj, _, ClassProperty p) ->
          in_both_paths
            ~test:(fun () -> self#compile_chain ChainLvalue root obj)
            ~assign:(fun () ->
              self#compile_property_assign e op
                { obj with node = ChainRoot }
                p rhs)
            ~pops:(self#chain_words ChainLvalue obj)
            ~null_value:(fun () ->
              match (op, e.ty) with
              | _, Void -> ()
              | EqAssign, _ -> self#compile_setter_value p rhs node
              | _ -> self#compile_owned rhs)
      | Member (_, _, ClassVariable _) ->
          in_both_paths
            ~test:(fun () -> self#compile_chain ChainLocation root body)
            ~assign:(fun () ->
              self#compile_variable_assign e op body rhs ~compile_lhs:(fun () ->
                  self#compile_lvalue_of_location body))
            ~pops:2
            ~null_value:(fun () ->
              match body.ty with
              | Delegate _ -> self#compile_delegate_value rhs
              | _ -> self#compile_owned rhs)
      | _ -> compiler_bug "invalid null-conditional assignment" (Some node)

    (* root?.body <- rhs. *)
    method private compile_null_cond_ref_assign node (root : expression)
        (body : expression) (rhs : expression) =
      let in_path ~test ~assign ~pops =
        test ();
        self#write_instruction1 PUSH (-1);
        self#write_instruction0 EQUALE;
        let null_addr = current_address + 2 in
        self#write_instruction1 IFNZ 0;
        assign ();
        let end_addr = current_address + 2 in
        self#write_instruction1 JUMP 0;
        self#write_address_at null_addr current_address;
        for _ = 1 to pops do
          self#write_instruction0 POP
        done;
        self#write_address_at end_addr current_address
      in
      match body.node with
      | Member (obj, _, ClassProperty p) ->
          in_path
            ~test:(fun () -> self#compile_chain ChainLvalue root obj)
            ~assign:(fun () ->
              self#compile_property_ref_assign node
                { obj with node = ChainRoot }
                p rhs)
            ~pops:(self#chain_words ChainLvalue obj)
      | Member (_, _, ClassVariable _) ->
          in_path
            ~test:(fun () -> self#compile_chain ChainLocation root body)
            ~assign:(fun () ->
              match self#slot_type body with
              | IFace _ -> self#compile_interface_assign ~is_init:false rhs
              | t -> self#compile_reference_assign ~is_init:false t rhs)
            ~pops:2
      | _ -> compiler_bug "invalid null-conditional assignment" (Some node)

    (* The lvalue of the variable [e] from its location on the stack. *)
    method private compile_lvalue_of_location (e : expression) =
      let t, indirect = referent (self#slot_type e) in
      if indirect then self#write_instruction0 REFREF;
      if Ownership.holds_object t then self#write_instruction0 REF

    (* --- temporaries --- *)

    (* Stores the value of [e] in the temporary [v], and releases [v] at the
       end of the full expression. The array of an array literal is released
       at the end of the block. *)
    method private compile_temporary (v : variable) (e : expression) =
      self#store_temporary v e;
      match (v.type_spec.ty, e.node) with
      | t, _ when is_scalar t -> ()
      | _, ArrayLiteral _ -> self#scope_add_var v
      | _ -> self#add_temporary v

    (* Stores the value of [e] in the temporary [v]. Leaves the location of a
       scalar, the two words of the location of a scalar or of an interface
       value, or the object. *)
    method private store_temporary (v : variable) (e : expression) =
      let i = var_index v in
      let store_new s ctor args =
        self#local_release i;
        self#local_ref i;
        Option.iter args ~f:(fun (args, f) -> self#compile_arguments args f);
        self#write_instruction2 NEW s ctor;
        self#write_instruction0 ASSIGN
      in
      match (v.type_spec.ty, e.node) with
      | t, ArrayLiteral es -> self#compile_array_literal v t es
      | t, _ when is_scalar t ->
          (* The variable holds the value to make a reference to it. *)
          self#compile_value e;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 SWAP;
          self#write_instruction1 PUSH i;
          self#write_instruction0 SWAP;
          self#write_instruction0 ASSIGN;
          self#write_instruction0 POP;
          self#local_ref i
      | _, New { ty = Struct (_, s); _ } -> store_new s (-1) None
      | ( _,
          Call
            ( { node = New { ty = Struct (_, s); _ }; _ },
              args,
              ConstructorCall f ) ) ->
          store_new s (fun_index f) (Some (args, f))
      | t, _ when is_two_word_type t ->
          self#compile_value e;
          self#local_release i;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH i;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 R_ASSIGN
      | t, _ ->
          (match t with
          | Ref (Delegate _) -> self#compile_delegate_value e
          | _ -> self#compile_value e);
          self#local_release i;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 SWAP;
          self#write_instruction1 PUSH i;
          self#write_instruction0 SWAP;
          self#write_instruction0 ASSIGN

    (* Makes the array of an array literal in the variable [v] of the array
       type [t]. Leaves the array. *)
    method private compile_array_literal (v : variable) t es =
      let elem_t =
        match t with
        | Array t -> t
        | _ -> compiler_bug "array literal of a non-array type" None
      in
      self#local_ref (var_index v);
      self#write_instruction0 REF;
      self#write_instruction0 DUP;
      self#compile_array_call "Free" elem_t;
      List.iter es ~f:(fun e ->
          self#write_instruction0 DUP;
          self#compile_argument (Some e) elem_t;
          self#compile_array_call "PushBack" elem_t)

    method private add_temporary (v : variable) =
      if not (List.mem temporaries v ~equal:phys_equal) then
        temporaries <- v :: temporaries

    (* --- operators --- *)

    method private compile_unary (e : expression) op (a : expression) =
      match (op, a.node) with
      | (PreInc | PreDec), Member (obj, _, ClassProperty p) ->
          self#compile_property_incdec e op obj p
      | _ -> self#compile_operator e op a

    method private compile_operator (e : expression) op (a : expression) =
      match op with
      | UPlus -> self#compile_value a
      | UMinus ->
          self#compile_value a;
          self#write_instruction0 (Opcodes.negate a.ty)
      | BitNot ->
          self#compile_value a;
          self#write_instruction0 COMPL
      | LogNot ->
          self#compile_value a;
          self#write_instruction0 NOT;
          (* The value of !b of AIN v11 is an int. *)
          if (not is_v12) && Poly.equal a.ty Bool then
            self#write_instruction0 ITOB
      | PreInc | PreDec ->
          self#compile_lvalue a;
          self#write_instruction0 DUP2;
          self#write_instruction0 (self#incdec_instruction e op a);
          self#write_instruction0 REF
      | PostInc | PostDec ->
          self#compile_lvalue a;
          self#write_instruction0 DUP2;
          self#write_instruction0 REF;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 (self#incdec_instruction e op a)

    method private incdec_instruction (e : expression) op (a : expression) =
      match Opcodes.incdec op (fst (referent a.ty)) with
      | Some instruction -> instruction
      | None ->
          compiler_bug "invalid inc/dec expression" (Some (ASTExpression e))

    method private compile_binary (e : expression) op (a : expression)
        (b : expression) =
      let node = ASTExpression e in
      match op with
      | LogAnd -> self#compile_logical ~short_circuit:IFZ ~value:0 a b
      | LogOr -> self#compile_logical ~short_circuit:IFNZ ~value:1 a b
      | RefEqual | RefNEqual -> (
          match (a.ty, b.ty) with
          | Option _, _ when is_marked a ->
              (* The mark tells whether the chain has a value. *)
              self#compile_marked ChainValue a;
              self#write_instruction0 SWAP;
              self#compile_discard_marked ChainValue a;
              self#write_instruction1 PUSH (-1);
              self#write_instruction0
                (match op with RefEqual -> EQUALE | _ -> NOTE)
          | IFace _, _ | _, IFace _ ->
              (* The objects of the interface values are compared. *)
              let operand (x : expression) =
                match (x.node, x.ty) with
                | Null, _ -> self#write_instruction1 PUSH (-1)
                | _, IFace _ ->
                    self#compile_value x;
                    self#write_instruction0 POP
                | _ -> self#compile_lvalue x
              in
              operand a;
              operand b;
              self#write_instruction0
                (match op with RefEqual -> EQUALE | _ -> NOTE)
          | ta, tb when is_ref_scalar ta || is_ref_scalar tb ->
              (* The locations of the scalars are compared. *)
              self#compile_lvalue a;
              self#compile_lvalue b;
              self#write_instruction0
                (match op with RefEqual -> R_EQUALE | _ -> R_NOTE)
          | _ ->
              (* The objects are compared. *)
              self#compile_lvalue a;
              self#compile_lvalue b;
              self#write_instruction0
                (match op with RefEqual -> EQUALE | _ -> NOTE))
      | _ -> (
          let ta = match a.ty with EnumType _ -> Jaf.Int | t -> t in
          (* The string operators release their operands. *)
          let operand (x : expression) =
            match x.ty with
            | String -> self#compile_owned x
            | _ -> self#compile_value x
          in
          operand a;
          operand b;
          match (Opcodes.binary ta op, ta, op) with
          | Some instruction, _, _ -> self#write_instruction0 instruction
          | None, String, Modulo -> (
              match Opcodes.string_format_type b.ty with
              | Some t -> self#write_instruction1 S_MOD t
              | None ->
                  compiler_bug "invalid type for string formatting" (Some node))
          | None, _, _ -> compiler_bug "invalid binary expression" (Some node))

    (* a && b and a || b. The value is [value] if [a] or [b] makes the jump of
       [short_circuit]. *)
    method private compile_logical ~short_circuit ~value a b =
      self#compile_value a;
      let a_addr = current_address + 2 in
      self#write_instruction1 short_circuit 0;
      self#compile_value b;
      let b_addr = current_address + 2 in
      self#write_instruction1 short_circuit 0;
      self#write_instruction1 PUSH (1 - value);
      let end_addr = current_address + 2 in
      self#write_instruction1 JUMP 0;
      self#write_address_at a_addr current_address;
      self#write_address_at b_addr current_address;
      self#write_instruction1 PUSH value;
      self#write_address_at end_addr current_address

    method private compile_cast (e : expression) (dst : jaf_type)
        (a : expression) =
      let is_integer : jaf_type -> bool = function
        | Int | EnumType _ -> true
        | _ -> false
      in
      let convert instruction =
        self#compile_value a;
        Option.iter instruction ~f:self#write_instruction0
      in
      match (a.ty, dst) with
      | src, Float when is_integer src -> convert (Some ITOF)
      | Float, dst when is_integer dst -> convert (Some FTOI)
      | src, Bool when is_integer src -> convert (Some ITOB)
      | (Int | Bool | EnumType _), (Int | EnumType _)
      | Bool, Bool
      | Float, Float
      | String, String
      | LongInt, LongInt ->
          convert None
      | (Int | Bool), LongInt -> convert (Some ITOLI)
      | LongInt, Int -> convert None
      | (Int | Bool | Float | LongInt | EnumType _), String ->
          compile_error
            "string(x) is not supported in AIN v11 and later. Use x.String()."
            (ASTExpression e)
      | String, Int -> convert (Some STOI)
      | String, Delegate (Some (_, d)) ->
          (* The method of the function of the name *)
          self#compile_owned a;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 SWAP;
          self#write_instruction1 DG_STR_TO_METHOD d
      | TyFunction _, TyMethod _ ->
          (* A function is a method without an object. *)
          self#compile_value a;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 SWAP
      | _ -> compiler_bug "invalid cast" (Some (ASTExpression e))

    method private compile_as_cast (e : expression) (dst : jaf_type)
        (a : expression) =
      match (a.ty, dst) with
      | IFace _, IFace (_, j) ->
          self#compile_interface_cast j a;
          self#write_instruction0 POP
      | IFace _, Struct (_, c) ->
          (* The object, which the interface value keeps *)
          self#compile_interface_cast c a;
          self#write_instruction0 POP;
          self#write_instruction0 POP
      | (Struct _ | Ref (Struct _)), IFace (_, i) ->
          self#compile_lvalue a;
          self#write_instruction1 X_ICAST i;
          self#write_instruction0 POP
      | (Int | Bool | EnumType _), EnumType _ -> self#compile_value a
      | _ -> compiler_bug "invalid as cast" (Some (ASTExpression e))

    (* --- assignments --- *)

    method private compile_assign (e : expression) op (lhs : expression)
        (rhs : expression) =
      match lhs.node with
      | NullCond (root, body) ->
          self#compile_null_cond_assign e op root body rhs
      | Member (obj, _, ClassProperty p) ->
          self#compile_property_assign e op obj p rhs
      | _ -> self#compile_variable_assign e op lhs rhs

    (* [compile_lhs] compiles the lvalue of [lhs]. *)
    method private compile_variable_assign ?compile_lhs (e : expression) op
        (lhs : expression) (rhs : expression) =
      let node = ASTExpression e in
      let compile_lhs =
        Option.value compile_lhs ~default:(fun () -> self#compile_lvalue lhs)
      in
      (* The assignment to a reference to an object assigns to the
         object. *)
      let t =
        match lhs.node with
        | Subscript _ | Ident _ | Member _ -> (
            match fst (referent (self#slot_type lhs)) with
            | Ref t when Ownership.is_object_type t -> t
            | t -> t)
        | _ -> lhs.ty
      in
      let assign instruction ~rhs:compile_rhs =
        compile_lhs ();
        compile_rhs rhs;
        self#write_instruction0 instruction
      in
      match (t, op) with
      | (String | Struct _ | Array _), EqAssign ->
          assign
            (Option.value_exn (object_assign_instruction t))
            ~rhs:self#compile_owned
      | String, PlusAssign -> assign S_PLUSA2 ~rhs:self#compile_owned
      | Delegate _, (EqAssign | PlusAssign | MinusAssign) ->
          assign
            (match op with
            | EqAssign -> DG_ASSIGN
            | PlusAssign -> DG_PLUSA
            | _ -> DG_MINUSA)
            ~rhs:self#compile_delegate_value
      | IFace _, _ ->
          compiler_bug "assignment to an interface reference" (Some node)
      | t, op -> (
          let t = match t with EnumType _ -> Jaf.Int | t -> t in
          match Opcodes.assign op t with
          | Some instruction -> assign instruction ~rhs:self#compile_value
          | None -> compiler_bug "invalid assignment" (Some node))

    (* --- properties --- *)

    (* Calls the accessor [f] of the object [obj]. [args] compiles the
       arguments. *)
    method private compile_accessor_call (obj : expression) (f : fundecl) ~args
        =
      (match obj.ty with
      | IFace _ -> self#compile_interface_method obj f None
      | _ ->
          self#compile_lvalue obj;
          self#write_instruction1 PUSH (fun_index f));
      args ();
      self#write_instruction1 CALLMETHOD (param_slots f)

    (* An assignment to a property calls an accessor. The set accessor leaves
       nothing, so a copy of the value is left below the call as the value of
       the assignment. A compound assignment passes the result of the
       operator to the set accessor. *)
    method private compile_property_assign (e : expression) op
        (obj : expression) (p : property) (rhs : expression) =
      let node = ASTExpression e in
      match op with
      | (PlusAssign | MinusAssign) when p.is_event ->
          let f =
            accessor p (match op with PlusAssign -> Add | _ -> Remove) node
          in
          self#compile_accessor_call obj f ~args:(fun () ->
              self#compile_arguments [ Some rhs ] f)
      | EqAssign ->
          let f = accessor p Set node in
          self#compile_accessor_call obj f ~args:(fun () ->
              self#compile_setter_value p rhs node;
              self#write_instruction0 DUP_X2;
              (* The set accessor takes its own copy of a string. *)
              if Ownership.is_object_type (setter_type p node) then
                self#write_instruction0 A_REF)
      | op ->
          let binop =
            match Opcodes.binary_op_of_assign op with
            | Some binop -> binop
            | None -> compiler_bug "invalid compound assignment" (Some node)
          in
          self#compile_property_get_for_set obj p ~twice:false node;
          (match e.ty with
          | String -> self#compile_owned rhs
          | _ -> self#compile_value rhs);
          self#write_instruction0 (self#property_operator e.ty binop node);
          self#write_instruction0 DUP_X2;
          if Ownership.is_object_type e.ty then self#write_instruction0 A_REF;
          self#write_instruction1 CALLMETHOD 1

    (* The value of an assignment to [p], which the set accessor takes. *)
    method private compile_setter_value (p : property) (rhs : expression) node =
      match setter_type p node with
      | IFace _ ->
          compiler_bug "= to an interface reference property" (Some node)
      | Ref t when is_v12 -> (
          (* The set accessor takes a copy of the object. *)
          match t with
          | Delegate _ -> self#compile_delegate_value rhs
          | _ -> self#compile_owned rhs)
      | Ref _ -> self#compile_lvalue rhs
      | t -> self#compile_argument (Some rhs) t

    (* obj.P <- rhs. The set accessor takes a reference. *)
    method private compile_property_ref_assign node (obj : expression)
        (p : property) (rhs : expression) =
      let f = accessor p Set node in
      self#compile_accessor_call obj f ~args:(fun () ->
          self#compile_argument (Some rhs) (setter_type p node))

    (* ++obj.P and --obj.P. The value is the value of the get accessor after
       the set accessor. *)
    method private compile_property_incdec (e : expression) op
        (obj : expression) (p : property) =
      let node = ASTExpression e in
      match obj.ty with
      | IFace _ ->
          (* The value is the value that the set accessor takes. *)
          self#compile_property_assign e
            (match op with PreInc -> PlusAssign | _ -> MinusAssign)
            obj p
            (make_expr ~ty:Int ~loc:e.loc (ConstInt 1))
      | _ ->
          self#compile_property_get_for_set obj p ~twice:true node;
          self#write_instruction1 PUSH 1;
          self#write_instruction0
            (self#property_operator e.ty
               (match op with PreInc -> Plus | _ -> Minus)
               node);
          self#write_instruction1 CALLMETHOD 1;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (fun_index (accessor p Get node));
          self#write_instruction1 CALLMETHOD 0

    (* Leaves the object and the set accessor of [p], and the value of the get
       accessor. The object is evaluated once. If [twice] is true, the object
       of a class is also left below them, with a 0 above it. *)
    method private compile_property_get_for_set (obj : expression) p ~twice node
        =
      match obj.ty with
      | IFace (iface, _) ->
          self#compile_value obj;
          self#write_instruction0 DUP2;
          self#compile_virtual_method iface (accessor p Set node) (Some node);
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 SWAP;
          self#compile_virtual_method iface (accessor p Get node) (Some node);
          self#write_instruction1 CALLMETHOD 0
      | _ ->
          self#compile_lvalue obj;
          self#write_instruction1 PUSH 0;
          self#write_instruction0 DUP2;
          if twice then self#write_instruction0 DUP2;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (fun_index (accessor p Set node));
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 SWAP;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (fun_index (accessor p Get node));
          self#write_instruction1 CALLMETHOD 0

    method private property_operator (t : jaf_type) op node =
      let t = match t with EnumType _ -> Jaf.Int | t -> t in
      match Opcodes.binary t op with
      | Some instruction -> instruction
      | None -> compiler_bug "invalid operator of a property" (Some node)

    (* A delegate value is always a new reference. *)
    method private compile_delegate_value (e : expression) =
      match (e.node, e.ty) with
      | Null, _ -> self#write_instruction0 DG_NEW
      | Ternary (c, a, b), _ ->
          self#compile_branches c a b ~f:self#compile_delegate_value
      | _, (TyMethod _ | TyFunction _) ->
          self#compile_value e;
          self#write_instruction0 DG_NEW_FROM_METHOD
      | _ -> self#compile_owned e

    (* lhs <- rhs, and the declaration of a reference variable with the
       initializer [rhs]. The location of the variable is on the stack. *)
    method private compile_reference_assign ~is_init (lhs_type : jaf_type)
        (rhs : expression) =
      let is_null = match rhs.node with Null -> true | _ -> false in
      if is_ref_scalar lhs_type then
        self#compile_scalar_reference_assign ~is_init ~is_null rhs
      else self#compile_object_reference_assign ~is_init ~is_null rhs

    (* The variable holds the location of a scalar, and the reference count of
       its page. *)
    method private compile_scalar_reference_assign ~is_init ~is_null rhs =
      let rhs_location () =
        if is_null then (
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0)
        else self#compile_lvalue rhs
      in
      self#write_instruction0 DUP2;
      if is_init && is_v12 then (
        self#write_instruction0 REF;
        self#write_instruction0 DELETE;
        rhs_location ();
        self#write_instruction0 R_ASSIGN;
        self#write_instruction0 POP;
        self#write_instruction0 (if is_null then POP else SP_INC))
      else (
        self#write_instruction0 REFREF;
        self#write_instruction0 POP;
        self#write_instruction0 DELETE;
        if is_init && not is_null then (
          (* The location of the variable stays below for SP_INC. *)
          self#write_instruction0 DUP2;
          rhs_location ();
          self#write_instruction0 R_ASSIGN;
          self#write_instruction0 POP;
          self#write_instruction0 POP;
          self#write_instruction0 REF;
          self#write_instruction0 SP_INC)
        else (
          rhs_location ();
          if not is_null then (
            self#write_instruction0 DUP_U2;
            self#write_instruction0 SP_INC);
          self#write_instruction0 R_ASSIGN;
          self#write_instruction0 POP;
          self#write_instruction0 POP))

    (* The variable holds an object, and a reference count of it. *)
    method private compile_object_reference_assign ~is_init ~is_null rhs =
      let rhs_object () =
        if is_null then self#write_instruction1 PUSH (-1)
        else self#compile_lvalue rhs
      in
      self#write_instruction0 DUP2;
      self#write_instruction0 REF;
      if is_v12 && not is_init then (
        (* The old object is released after the new one is evaluated. *)
        rhs_object ();
        self#write_instruction0 SWAP;
        self#write_instruction0 DELETE;
        self#write_instruction0 ASSIGN;
        self#write_instruction0 SP_INC)
      else (
        self#write_instruction0 DELETE;
        rhs_object ();
        match (is_init, is_null) with
        | true, _ ->
            self#write_instruction0 ASSIGN;
            self#write_instruction0
              (if is_null && not is_v12 then POP else SP_INC)
        | false, true ->
            self#write_instruction0 ASSIGN;
            self#write_instruction0 POP
        | false, false ->
            self#write_instruction0 DUP;
            self#write_instruction0 SP_INC;
            self#write_instruction0 ASSIGN;
            self#write_instruction0 POP)

    (* --- calls --- *)

    (* [delegate] is the delegate type of the first argument of the call. *)
    method private compile_argument ?delegate (arg : expression option)
        (t : jaf_type) =
      match arg with
      | None -> compiler_bug "missing argument" None
      | Some arg -> (
          match t with
          | Ref t when is_scalar t -> (
              match arg.node with
              | Null ->
                  self#write_instruction1 PUSH (-1);
                  self#write_instruction1 PUSH 0
              | _ -> self#compile_lvalue arg)
          | Ref _ -> self#compile_lvalue arg
          | VarRef _ -> self#compile_location arg
          | Delegate _ -> self#compile_delegate_value arg
          | HLLFunc -> self#compile_function_argument ?delegate arg
          | _ -> self#compile_owned arg)

    (* An argument of the type hll_func: an object and a function. *)
    method private compile_function_argument ?delegate (arg : expression) =
      match (arg.node, arg.ty, delegate) with
      | FuncAddr (_, Some f), _, _ ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH (fun_index f)
      | _, TyMethod _, _ -> self#compile_value arg
      | _, String, Some d ->
          (* The function of the name, as a method of the delegate type of
             the first argument *)
          self#compile_owned arg;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 SWAP;
          self#write_instruction1 DG_STR_TO_METHOD d
      | _ -> compiler_bug "invalid hll_func argument" (Some (ASTExpression arg))

    method private compile_arguments args (f : fundecl) =
      let delegate =
        match args with
        | Some { ty = Delegate (Some (_, d)) | Ref (Delegate (Some (_, d))); _ }
          :: _ ->
            Some d
        | _ -> None
      in
      List.iter2_exn args (TypeRules.parameter_types f args) ~f:(fun arg t ->
          self#compile_argument ?delegate arg t)

    method private compile_call (e : expression) (callee : expression) args
        call_type =
      let node = ASTExpression e in
      match call_type with
      | FunctionCall f ->
          self#compile_arguments args f;
          self#write_instruction1 CALLFUNC (fun_index f)
      | MethodCall f -> (
          match callee.node with
          | Member (({ ty = IFace _; _ } as obj), _, _) ->
              self#compile_interface_method obj f (Some node);
              self#compile_arguments args f;
              self#write_instruction1 CALLMETHOD (param_slots f)
          | Member (obj, _, _) ->
              self#compile_lvalue obj;
              self#write_instruction1 PUSH (fun_index f);
              self#compile_arguments args f;
              self#write_instruction1 CALLMETHOD (param_slots f)
          | _ -> compiler_bug "method call without an object" (Some node))
      | BuiltinCall Assert ->
          self#compile_arguments args
            (Builtin.fundecl_of_builtin ctx Assert Void None);
          self#write_instruction0 ASSERT
      | ConstructorCall _ ->
          compiler_bug "constructor call without a temporary" (Some node)
      | SystemCall sys ->
          self#compile_arguments args (Builtin.fundecl_of_syscall sys);
          self#write_instruction1 CALLSYS (int_of_syscall sys)
      | HLLCall (lib, f) ->
          self#compile_arguments args f;
          (* A function of Array takes the data type of the elements. *)
          let elem_type =
            match (lib.hll_name, args) with
            | "Array", Some { ty = Array t | Ref (Array t); _ } :: _ ->
                Ain.Type.int_of_data_type (Ain.version ctx.ain)
                  (jaf_to_ain_type t)
            | _ -> -1
          in
          self#write_instruction3 CALLHLL
            (Option.value_exn lib.index)
            (fun_index f) elem_type
      | BuiltinCall builtin -> (
          (* A method of a built-in type without a library is an instruction.
             The VM of AIN v11 has the instructions of some methods of
             delegates, and the VM of AIN v12 has none. *)
          let instruction = Opcodes.builtin_method builtin in
          self#check_instruction instruction;
          match callee.node with
          | Member (obj, _, BuiltinMethod _) ->
              self#compile_lvalue obj;
              let receiver_type = match obj.ty with Ref t -> t | t -> t in
              self#compile_arguments args
                (Builtin.fundecl_of_builtin ctx builtin receiver_type None);
              self#write_instruction0 instruction
          | _ -> compiler_bug "built-in method without an object" (Some node))
      | DelegateCall f ->
          (* DG_CALL calls the functions of the delegate one by one, and
             jumps to the end after the last one. *)
          let d = fun_index f in
          self#compile_lvalue callee;
          self#compile_arguments args f;
          self#write_instruction1 DG_CALLBEGIN d;
          let loop_addr = current_address in
          self#write_instruction2 DG_CALL d 0;
          self#write_instruction1 JUMP loop_addr;
          self#write_address_at (loop_addr + 6) current_address
      | FuncTypeCall _ -> compiler_bug "functype call" (Some node)
      | UnresolvedCall -> compiler_bug "unresolved call" (Some node)

    (* --- statements --- *)

    (* The condition of a control statement is a full expression. *)
    method private compile_condition (e : expression) =
      self#compile_value e;
      self#release_temporaries

    (* An expression statement, and the increment of a for statement. *)
    method private compile_expression_statement (e : expression) =
      match e.node with
      | Assign
          ( EqAssign,
            ({ node = Member (_, _, ClassVariable _); ty; _ } as lhs),
            rhs )
        when in_auto_accessor && Ownership.is_object_type ty ->
          (* The assignment to the backing field. The instruction copies the
             contents of the value, so the value needs no copy. *)
          self#compile_lvalue lhs;
          self#compile_value rhs;
          self#write_instruction0
            (Option.value_exn (object_assign_instruction ty));
          self#write_instruction0 POP
      | Assign
          ( ((PlusAssign | MinusAssign) as op),
            {
              node =
                NullCond
                  ( root,
                    ({
                       node = Member (_, _, ClassVariable _);
                       ty = Delegate _;
                       _;
                     } as body) );
              _;
            },
            rhs ) ->
          (* Each path releases its delegate. *)
          self#compile_null_cond_assign ~discard:true e op root body rhs;
          self#release_temporaries
      | _ when is_marked e ->
          self#compile_marked ChainValue e;
          self#release_temporaries;
          self#write_instruction0 POP;
          self#compile_discard_marked ChainValue e
      | _ ->
          self#compile_value e;
          self#release_temporaries;
          self#compile_discard e

    method compile_statement (stmt : statement) =
      if is_v12 then self#compile_lambdas (lambdas_of_statement stmt);
      self#mark_location stmt.loc;
      (* The variables that are out of scope after a jump *)
      List.iter (List.rev stmt.delete_vars) ~f:self#compile_delete_var;
      match stmt.node with
      | EmptyStatement -> ()
      | Declarations decls ->
          List.iter decls.vars ~f:self#compile_variable_declaration
      | Expression e -> self#compile_expression_statement e
      | Compound stmts -> self#compile_block stmts
      | Label name -> self#add_label name stmt
      | If (test, con, alt) -> self#compile_if test con alt
      | While (test, body) ->
          let loop_addr = current_address in
          self#start_loop loop_addr;
          self#compile_condition test;
          let break_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          self#compile_statement body;
          self#write_instruction1 JUMP loop_addr;
          self#write_address_at break_addr current_address;
          self#end_loop
      | DoWhile (test, body) ->
          let loop_addr = current_address in
          self#start_loop (-1);
          self#compile_statement body;
          self#resolve_continues;
          self#compile_condition test;
          self#write_instruction1 IFNZ loop_addr;
          self#end_loop
      | For (init, test, inc, body) -> self#compile_for init test inc body
      | Goto name -> self#write_goto name stmt
      | Continue -> self#add_continue (ASTStatement stmt)
      | Break ->
          self#push_break_addr (current_address + 2) (ASTStatement stmt);
          self#write_instruction1 JUMP 0
      | Switch (e, stmts) ->
          (match e.ty with
          | String -> self#compile_owned e
          | _ -> self#compile_value e);
          self#release_temporaries;
          self#start_switch e.ty (ASTExpression e);
          self#push_break_addr (current_address + 2) (ASTStatement stmt);
          self#write_instruction1 JUMP 0;
          (* In AIN v12, the variables declared in the body are released only
             by break. In AIN v11, they are the variables of the enclosing
             block. *)
          if is_v12 then self#start_scope;
          List.iter stmts ~f:self#compile_statement;
          if is_v12 then self#end_scope ~release:false ();
          self#end_switch
      | Case { node; _ } -> self#add_switch_case node (ASTStatement stmt)
      | Default -> self#set_switch_default (ASTStatement stmt)
      | Return e -> self#compile_return e
      | Jump name ->
          self#write_instruction1 S_PUSH (self#add_string name);
          self#write_instruction0 CALLONJUMP
      | Jumps e ->
          self#compile_owned e;
          self#write_instruction0 CALLONJUMP
      | Message msg -> self#write_instruction1 MSG (self#add_message msg)
      | RefAssign
          ( ({ node = Ident _ | Member (_, _, ClassVariable _) | Subscript _; _ }
             as lhs),
            rhs ) ->
          let t = self#slot_type lhs in
          self#compile_location lhs;
          (* The element variable of foreach refers to the element. *)
          (match t with
          | VarRef _ -> self#write_instruction0 REFREF
          | _ -> ());
          (match t with
          | IFace _ | VarRef (IFace _) ->
              (* The backing field of an auto-implemented property takes the
                 value as a declaration does. *)
              self#compile_interface_assign ~is_init:in_auto_accessor rhs
          | VarRef t | t -> self#compile_reference_assign ~is_init:false t rhs);
          self#release_temporaries
      | ObjSwap (a, b) ->
          self#compile_location a;
          self#compile_location b;
          self#write_instruction1 OBJSWAP
            (Ain.Type.int_of_data_type (Ain.version ctx.ain)
               (jaf_to_ain_type a.ty));
          self#release_temporaries
      | RefAssign ({ node = Member (obj, _, ClassProperty p); _ }, rhs) ->
          self#compile_property_ref_assign (ASTStatement stmt) obj p rhs;
          self#release_temporaries
      | RefAssign ({ node = NullCond (root, body); _ }, rhs) ->
          self#compile_null_cond_ref_assign (ASTStatement stmt) root body rhs;
          self#release_temporaries
      | RefAssign _ ->
          compiler_bug "invalid reference assignment" (Some (ASTStatement stmt))
      | ForEach
          {
            reverse;
            elem;
            index = Some index;
            container = { node = DummyRef (c, e); _ };
            body;
          } ->
          self#compile_foreach ~reverse elem index c e body
      | ForEach _ ->
          compiler_bug "foreach without variables" (Some (ASTStatement stmt))

    (* The variable [c] refers to the array of [e] in the loop. *)
    method private compile_foreach ~reverse elem index c (e : expression) body =
      let elem_t =
        match c.type_spec.ty with
        | Ref (Array t) -> t
        | _ -> compiler_bug "foreach over a non-array" (Some (ASTExpression e))
      in
      let i = var_index index and c_i = var_index c in
      let numof () =
        self#local_ref c_i;
        self#write_instruction0 REF;
        self#compile_array_call "Numof" elem_t
      in
      self#start_scope;
      self#store_temporary c e;
      (* The variable takes a reference to the array. In AIN v12, it takes the
         new array that a call makes. *)
      self#write_instruction0
        (if is_v12 && not (Ownership.is_borrowed e) then POP else SP_INC);
      self#local_ref i;
      if reverse then numof () else self#write_instruction1 PUSH (-1);
      self#write_instruction0 ASSIGN;
      self#write_instruction0 POP;
      self#release_temporaries;
      let loop_addr = current_address in
      self#start_loop loop_addr;
      self#local_ref i;
      self#write_instruction0 (if reverse then DEC else INC);
      self#local_ref i;
      self#write_instruction0 REF;
      if reverse then (
        self#write_instruction1 PUSH 0;
        self#write_instruction0 GTE)
      else (
        numof ();
        self#write_instruction0 LT);
      let break_addr = current_address + 2 in
      self#write_instruction1 IFZ 0;
      (* The element variable refers to the element. *)
      self#local_ref (var_index elem);
      self#local_ref c_i;
      self#write_instruction0 REF;
      self#local_ref i;
      self#write_instruction0 REF;
      (match elem_t with
      | IFace _ ->
          self#write_instruction1 PUSH 2;
          self#write_instruction0 MUL
      | _ -> ());
      self#write_instruction0 R_ASSIGN;
      self#write_instruction0 POP;
      self#write_instruction0 POP;
      self#compile_statement body;
      self#write_instruction1 JUMP loop_addr;
      self#write_address_at break_addr current_address;
      self#end_loop;
      self#local_delete c_i;
      self#end_scope ()

    (* The variable of the condition "e is T x" takes the result of the cast
       "e as T". The value is true if the cast succeeds. *)
    method private compile_condition_declaration (v : variable) =
      match (v.type_spec.ty, v.initval) with
      | ( (Struct (_, s) | IFace (_, s)),
          Some { node = AsCast (({ ty = IFace _; _ } as e), _); _ } ) ->
          self#compile_interface_cast s e;
          self#write_instruction0 POP;
          self#write_instruction0 PUSHLOCALPAGE;
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction1 PUSH (var_index v);
          self#write_instruction0 DUP_X2;
          self#write_instruction0 POP;
          self#write_instruction0 R_ASSIGN;
          self#write_instruction0 POP;
          self#write_instruction0 DUP;
          self#write_instruction0 SP_INC;
          self#write_instruction1 PUSH (-1);
          self#write_instruction0 NOTE
      | _ ->
          compiler_bug "invalid declaration in a condition"
            (Some (ASTVariable v))

    method private compile_if test con alt =
      match test.node with
      | Unary (LogNot, ({ node = CondDecl v; _ } as cond)) ->
          (* The variable is a variable of the enclosing block. *)
          self#scope_add_var v;
          self#compile_condition cond;
          let end_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          self#compile_statement con;
          self#write_address_at end_addr current_address
      | _ -> self#compile_if_else test con alt

    method private compile_if_else test con alt =
      let has_else =
        match alt.node with EmptyStatement -> false | _ -> true
      in
      (* The variable declared in the condition is released at the start of
         the else path and at the end of the then path. *)
      let release_declaration () =
        match test.node with
        | CondDecl v -> self#local_delete (var_index v)
        | _ -> ()
      in
      self#compile_condition test;
      let else_addr =
        if is_v12 then (
          let then_addr = current_address + 2 in
          self#write_instruction1 IFNZ 0;
          release_declaration ();
          let else_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          self#write_address_at then_addr current_address;
          else_addr)
        else
          let else_addr = current_address + 2 in
          self#write_instruction1 IFZ 0;
          else_addr
      in
      self#compile_statement con;
      release_declaration ();
      if has_else then (
        let end_addr = current_address + 2 in
        self#write_instruction1 JUMP 0;
        self#write_address_at else_addr current_address;
        self#compile_statement alt;
        self#write_address_at end_addr current_address)
      else self#write_address_at else_addr current_address

    (* The for-init declaration is in the enclosing block, which releases its
       variables. *)
    method private compile_for init test inc body =
      self#compile_statement init;
      self#start_scope;
      (match (test, inc) with
      | None, None ->
          let loop_addr = current_address in
          self#start_loop loop_addr;
          self#compile_statement body;
          self#write_instruction1 JUMP loop_addr;
          self#end_loop
      | _ ->
          let test_addr = current_address in
          let break_addr =
            Option.map test ~f:(fun e ->
                self#compile_condition e;
                let break_addr = current_address + 2 in
                self#write_instruction1 IFZ 0;
                break_addr)
          in
          let body_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          let loop_addr = current_address in
          self#start_loop loop_addr;
          Option.iter inc ~f:self#compile_expression_statement;
          self#write_instruction1 JUMP test_addr;
          if is_v12 && Option.is_some test then
            self#write_instruction1 JUMP test_addr;
          self#write_address_at body_addr current_address;
          self#compile_statement body;
          self#write_instruction1 JUMP loop_addr;
          Option.iter break_addr ~f:(fun addr ->
              self#write_address_at addr current_address);
          self#end_loop);
      self#end_scope ()

    (* RETURN releases all the local variables, so the temporaries are not
       released before it. *)
    method private compile_return (e : expression option) =
      let f = Option.value_exn current_function in
      (match e with
      | None -> ()
      | Some e -> (
          let is_null = match e.node with Null -> true | _ -> false in
          match f.return.ty with
          | t when is_ref_scalar t ->
              self#compile_argument (Some e) t;
              if not is_null then (
                self#write_instruction0 DUP_U2;
                self#write_instruction0 SP_INC)
          | IFace _ ->
              self#compile_value e;
              if not is_null then (
                self#write_instruction0 DUP_U2;
                self#write_instruction0 SP_INC)
          | Ref _ ->
              self#compile_lvalue e;
              if not is_null then (
                self#write_instruction0 DUP;
                self#write_instruction0 SP_INC)
          | _ -> self#compile_owned e));
      temporaries <- [];
      self#write_instruction0 RETURN

    (* --- declarations --- *)

    method private compile_variable_declaration (v : variable) =
      if not v.is_const then (
        self#scope_add_var v;
        let i = var_index v in
        let lhs =
          {
            node = Ident (v.name, LocalVariable v);
            ty = v.type_spec.ty;
            loc = v.location;
          }
        in
        let assign rhs =
          self#compile_expression_statement
            (make_expr ~ty:v.type_spec.ty ~loc:v.location
               (Assign (EqAssign, lhs, rhs)))
        in
        let default value = make_expr ~ty:v.type_spec.ty value in
        match (self#slot_type lhs, v.type_spec.ty) with
        | IFace _, _ ->
            self#local_ref i;
            self#compile_interface_assign ~is_init:true
              (Option.value v.initval ~default:(default Null));
            self#release_temporaries
        | _, Struct (_, s) -> (
            match v.initval with
            | None -> self#local_create i s
            | Some rhs when is_v12 && in_auto_accessor ->
                (* The variable that keeps the old value of the backing field.
                   It holds no object yet, so no object is released. The new
                   object takes the contents of the value. *)
                self#local_ref i;
                self#write_instruction0 DUP2;
                self#write_instruction2 NEW s (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 REF;
                self#compile_lvalue rhs;
                self#write_instruction0 SR_ASSIGN;
                self#write_instruction0 POP;
                self#release_temporaries
            | Some rhs when is_v12 ->
                (* A new object takes a copy of the value. *)
                self#local_ref i;
                self#write_instruction0 DUP2;
                self#write_instruction0 REF;
                self#write_instruction0 DELETE;
                self#write_instruction0 DUP2;
                self#write_instruction2 NEW s (-1);
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP;
                self#write_instruction0 REF;
                self#compile_owned rhs;
                self#write_instruction0 SR_ASSIGN;
                self#release_temporaries;
                self#write_instruction0 DELETE
            | Some rhs ->
                self#local_create i s;
                assign rhs)
        | _, Array t -> (
            match (v.initval, v.array_dim) with
            | Some { node = ArrayLiteral es; ty; _ }, _ ->
                (* AIN v12 makes the array in the variable. *)
                self#compile_array_literal v ty es;
                self#write_instruction0 POP;
                self#release_temporaries
            | Some rhs, _ -> assign rhs
            | None, [] ->
                self#local_ref i;
                self#write_instruction0 REF;
                self#compile_array_call "Free" t
            | None, dims ->
                (* Array.Alloc takes four dimensions. *)
                self#local_ref i;
                self#write_instruction0 REF;
                List.iter dims ~f:self#compile_value;
                for _ = List.length dims to 3 do
                  self#write_instruction1 PUSH (-1)
                done;
                self#compile_array_call "Alloc" t)
        | _, (Ref _ as t) ->
            self#local_ref i;
            self#compile_reference_assign ~is_init:true t
              (Option.value v.initval ~default:(default Null));
            self#release_temporaries
        | _, Delegate _ -> (
            match v.initval with
            | Some rhs -> assign rhs
            | None ->
                self#local_ref i;
                self#write_instruction0 REF;
                if is_v12 then (
                  self#write_instruction0 DG_NEW;
                  self#write_instruction0 DG_ASSIGN;
                  self#write_instruction0 DELETE)
                else self#write_instruction0 DG_CLEAR)
        | _, t ->
            assign
              (match (v.initval, t) with
              | Some rhs, _ -> rhs
              | None, Float -> default (ConstFloat 0.0)
              | None, String -> default (ConstString "")
              | None, _ -> default (ConstInt 0)))

    method private compile_block (stmts : statement list) =
      self#start_scope;
      List.iter stmts ~f:self#compile_statement;
      self#end_scope ()

    (* The value that a function returns at the end of its body. *)
    method private compile_default_return (f : fundecl) =
      match f.return.ty with
      | Void -> ()
      | t when is_two_word_type t ->
          self#write_instruction1 PUSH (-1);
          self#write_instruction1 PUSH 0
      | String -> self#write_instruction1 S_PUSH (self#add_string "")
      | Float -> self#write_instruction1_float F_PUSH 0.0
      | t when is_scalar t -> self#write_instruction1 PUSH 0
      | _ -> self#write_instruction1 PUSH (-1)

    (* The initializer of a class that implements interfaces makes the member
       <vtable>, the array of the methods that implement them. *)
    method private compile_vtable (f : fundecl) =
      match f.class_name with
      | Some name when String.equal f.name "0" || String.equal f.name "2" ->
          let s = Hashtbl.find_exn ctx.structs name in
          if not (List.is_empty s.interfaces) then (
            self#write_instruction0 PUSHSTRUCTPAGE;
            self#write_instruction1 PUSH 0;
            self#write_instruction0 REF;
            self#write_instruction0 DUP;
            self#write_instruction1 PUSH (List.length s.vtable);
            for _ = 1 to 3 do
              self#write_instruction1 PUSH (-1)
            done;
            self#compile_array_call "Alloc" Int;
            List.iteri s.vtable ~f:(fun i m ->
                self#write_instruction0 DUP;
                self#write_instruction1 PUSH i;
                self#write_instruction1 PUSH (fun_index (entry_fundecl m));
                self#write_instruction0 ASSIGN;
                self#write_instruction0 POP);
            self#write_instruction0 POP)
      | _ -> ()

    (** Emits a function. *)
    method compile_function (f : fundecl) =
      let is_null = String.equal (mangled_name f) "NULL" in
      (* Methods and the struct initializer S@0 have no ENDFUNC. *)
      let endfunc =
        (not is_null)
        && (Option.is_none f.class_name
           || f.is_static || f.is_lambda || String.equal f.name "2")
      in
      self#write_function f ~endfunc ~body:(fun () ->
          let body = Option.value_exn f.body in
          if not is_v12 then self#compile_lambdas (lambdas_of_body body);
          self#compile_vtable f;
          self#compile_block body;
          if not (f.is_label || is_null) then (
            self#compile_default_return f;
            self#write_instruction0 RETURN));
      if not (List.is_empty temporaries) then
        compiler_bug "temporary variables are not released"
          (Some (ASTDeclaration (Function f)))

    (* The code of a lambda is in the code of the enclosing function, which
       jumps over it. In AIN v11, the lambdas are at the start of the
       function. In AIN v12, a lambda is before the statement that has it. *)
    method private compile_lambdas (lambdas : fundecl list) =
      List.iter lambdas ~f:(fun f ->
          let jump_addr = current_address + 2 in
          self#write_instruction1 JUMP 0;
          (* A lambda does not release the variables of the enclosing
             function. *)
          let enclosing_scopes = scopes in
          scopes <- Stack.create ();
          self#compile_function f;
          scopes <- enclosing_scopes;
          self#write_address_at jump_addr current_address)

    (* The functions that the compiler generates for the enum [e]. Each
       function compares its argument with the values of the enum in the
       order of declaration. *)
    method private compile_enum_functions (e : jaf_enum) =
      let argument () =
        self#local_ref 0;
        self#write_instruction0 REF
      in
      (* For each value that [test] finds equal to the argument on the
         stack, [found] leaves the return value of the function. *)
      let each_value ~test ~found =
        List.iter e.values ~f:(fun (name, n) ->
            self#write_instruction0 DUP;
            test name n;
            let next_addr = current_address + 2 in
            self#write_instruction1 IFZ 0;
            found name n;
            self#write_instruction0 RETURN;
            self#write_address_at next_addr current_address)
      in
      let equal_value _ n =
        self#write_instruction1 PUSH n;
        self#write_instruction0 EQUALE
      in
      let equal_name name _ =
        self#write_instruction0 A_REF;
        self#write_instruction1 S_PUSH (self#add_string name);
        self#write_instruction0 S_EQUALE
      in
      let return_value f =
        self#write_instruction0 POP;
        f ();
        self#write_instruction0 RETURN
      in
      let no_value () =
        self#write_instruction1 PUSH (-1);
        self#write_instruction1 PUSH (-1)
      in
      let get_list (f : fundecl) =
        (* The variable "result" holds the array. *)
        let a_f = Ain.get_function_by_index ctx.ain (fun_index f) in
        let params = List.take a_f.vars a_f.nr_args in
        Ain.write_function ctx.ain
          {
            a_f with
            vars =
              params
              @ [
                  Ain.Variable.make ~index:(List.length params) "result"
                    (jaf_to_ain_type f.return.ty);
                ];
          };
        self#local_ref 0;
        self#write_instruction0 REF;
        self#write_instruction0 DUP;
        self#write_instruction1 PUSH (List.length e.values);
        for _ = 1 to 3 do
          self#write_instruction1 PUSH (-1)
        done;
        self#compile_array_call "Alloc" (EnumType (e.name, e.index));
        List.iteri e.values ~f:(fun i (_, n) ->
            self#write_instruction0 DUP;
            self#write_instruction1 PUSH i;
            self#write_instruction1 PUSH n;
            self#write_instruction0 ASSIGN;
            self#write_instruction0 POP);
        self#write_instruction0 DUP;
        self#write_instruction0 SP_INC;
        self#write_instruction0 RETURN
      in
      List.iter e.functions ~f:(fun f ->
          let body () =
            match
              ( String.chop_prefix f.name ~prefix:e.name,
                List.map f.params ~f:(fun v -> v.type_spec.ty) )
            with
            | Some "@String", _ ->
                argument ();
                each_value ~test:equal_value ~found:(fun name _ ->
                    self#write_instruction0 POP;
                    self#write_instruction1 S_PUSH (self#add_string name));
                return_value (fun () ->
                    self#write_instruction1 S_PUSH (self#add_string ""))
            | Some "::Parse", [ String ] ->
                argument ();
                each_value ~test:equal_name ~found:(fun _ n ->
                    self#write_instruction0 POP;
                    self#write_instruction1 PUSH n;
                    self#write_instruction1 PUSH 0);
                return_value no_value
            | Some "::Parse", _ ->
                argument ();
                each_value ~test:equal_value ~found:(fun _ _ ->
                    self#write_instruction1 PUSH 0);
                return_value no_value
            | Some "::GetList", _ -> get_list f
            | Some "::IsExist", _ ->
                argument ();
                each_value ~test:equal_value ~found:(fun _ _ ->
                    self#write_instruction0 POP;
                    self#write_instruction1 PUSH 1);
                return_value (fun () -> self#write_instruction1 PUSH 0)
            | Some "::Numof", _ ->
                self#write_instruction1 PUSH (List.length e.values);
                self#write_instruction0 RETURN
            | _ -> compiler_bug ("unknown function of an enum: " ^ f.name) None
          in
          self#write_function f ~endfunc:true ~body)

    method private compile_accessor (a : accessor) =
      if Option.is_some a.func.body then (
        in_auto_accessor <- a.is_auto;
        self#compile_function a.func;
        in_auto_accessor <- false)

    (** Compiles the declarations of a source file, and ends the code with the
        EOF instruction that [eof] gives. *)
    method compile ?(eof : CodeWriter.eof = fun ~has_code:_ -> None)
        (decls : declaration list) =
      let compile_decl = function
        | Jaf.Function f -> self#compile_function f
        | StructDef d ->
            List.iter d.decls ~f:(function
              | AccessSpecifier _ | MemberDecl _ -> ()
              | Constructor f | Destructor f | Method f ->
                  if Option.is_some f.body then self#compile_function f
              | Property p -> List.iter p.accessors ~f:self#compile_accessor)
        | Global _ | GlobalGroup _ | FuncTypeDef _ | DelegateDef _
        | InterfaceDef _ ->
            ()
        | Enum { name = Some name; _ } ->
            self#compile_enum_functions (Hashtbl.find_exn ctx.enums name)
        | Enum { name = None; _ } as d ->
            compiler_bug "anonymous enum" (Some (ASTDeclaration d))
      in
      List.iter decls ~f:compile_decl;
      self#write_eof eof;
      self#write_buffer
  end

let compile ?eof ctx decls debug_info =
  (new jaf_compiler ctx debug_info)#compile ?eof decls
