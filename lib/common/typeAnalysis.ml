(* Copyright (C) 2021 Nunuhara Cabbage <nunuhara@haniwa.technology>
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

open Base
open Jaf
open CompileError
open TypeRules
open NameResolution

let sprintf = Printf.sprintf

(* The type of the value of the property: the return type of its get
   accessor, or the type of the parameter of its other accessors. *)
let property_type (p : property) =
  match find_accessor p Get with
  | Some a -> a.func.return.ty
  | None -> (
      match
        List.find_map p.accessors ~f:(fun a ->
            match a.kind with
            | Set | Add | Remove -> List.hd a.func.params
            | Get | Preset | Postset | Post -> None)
      with
      | Some v -> v.type_spec.ty
      | None -> p.type_spec.ty)

let is_array_literal (e : expression) =
  match e.node with ArrayLiteral _ -> true | _ -> false

(* The type of the object of a struct or an array value, or of a reference
   to it. *)
let object_type = function
  | ((Struct _ | Array _) as t) | Ref ((Struct _ | Array _) as t) -> Some t
  | _ -> None

class type_analyze_visitor ctx =
  object (self)
    inherit ivisitor as super
    val mutable errors : compile_error list = []

    (* The auto-implemented property or event whose hook is being visited.
       In the hook, the name of the property is its backing field. *)
    val mutable hook_property : property option = None

    (* The types of the roots of the "?." chains whose bodies are being
       visited, innermost first. *)
    val mutable chain_roots : jaf_type list = []
    method errors = List.rev errors

    method catch_errors f =
      try f () with Compile_error e -> errors <- e :: errors

    (* An expression is visited in one of three ways.
       - [visit_target] gives types to the expression and its
         subexpressions. This is all that the left side of an assignment
         needs.
       - [visit_operand] also checks that the value can be read. The
         context of the operand gives the type of an array literal.
       - [visit_expression] is for an operand without such a context: an
         array literal has the type of its first element. *)
    method! visit_expression expr =
      self#visit_operand expr;
      if is_array_literal expr then
        check_array_literal ctx (ASTExpression expr) expr.ty expr

    method private visit_operand (expr : expression) =
      self#visit_target expr;
      self#check_readable expr

    method private visit_target (expr : expression) =
      self#make_cast expr;
      (match expr.node with
      | Assign (_, lhs, rhs) ->
          self#visit_target lhs;
          self#visit_operand rhs
      | Unary ((PreInc | PreDec | PostInc | PostDec), e) -> self#visit_target e
      | Member (obj, _, _) -> self#visit_target obj
      | Call ({ node = New ts; _ }, args, _) ->
          self#visit_type_specifier ts;
          List.iter args ~f:(Option.iter ~f:self#visit_operand)
      | Call (f, args, _) ->
          self#visit_target f;
          List.iter args ~f:(Option.iter ~f:self#visit_operand)
      | NullCond (root, body) ->
          self#visit_expression root;
          self#check_chain_root root;
          let outer = chain_roots in
          chain_roots <- root.ty :: outer;
          Exn.protect
            ~f:(fun () -> self#visit_target body)
            ~finally:(fun () -> chain_roots <- outer)
      | NullCoalesce (a, b) ->
          self#visit_expression a;
          self#visit_operand b
      | ArrayLiteral es -> List.iter es ~f:self#visit_operand
      | Generic (e, _) -> self#visit_target e
      | _ -> super#visit_expression expr);
      self#type_expression expr

    (* The type that the name [name] means in a cast "T(e)": a class, an
       interface, an enum, or a numeric type. *)
    method private cast_target name =
      match name with
      | "int" -> Some Int
      | "float" -> Some Float
      | "bool" -> Some Bool
      | _ -> (
          match
            (Hashtbl.find ctx.structs name, Hashtbl.find ctx.enums name)
          with
          | Some s, _ when s.is_interface -> Some (IFace (name, s.index))
          | Some s, _ -> Some (Struct (name, s.index))
          | None, Some e -> Some (EnumType (e.name, e.index))
          | None, None -> None)

    (* In AIN v12, "T(e)" is a cast if T is the name of a type and not the
       name of a value. *)
    method private make_cast (expr : expression) =
      match expr.node with
      | Call ({ node = Ident (name, UnresolvedIdent); _ }, [ Some arg ], _)
        when ctx.version >= 1200 -> (
          match resolve ctx self#envs name with
          | UnresolvedName ->
              Option.iter (self#cast_target name) ~f:(fun t ->
                  expr.node <- Cast (t, arg))
          | _ -> ())
      | _ -> ()

    (* A property without a get accessor has no value. *)
    method private check_readable (expr : expression) =
      match expr.node with
      | Member (_, _, ClassProperty p) when Option.is_none (find_accessor p Get)
        ->
          compile_error ("No get accessor: " ^ p.name) (ASTExpression expr)
      | NullCond (_, body) -> self#check_readable body
      | _ -> ()

    (* True if the current function belongs to the class of [obj]. *)
    method private is_in_class (obj : expression) =
      match (self#env#current_function, obj.ty) with
      | Some { class_index = Some i; _ }, (Struct (_, j) | Ref (Struct (_, j)))
        ->
          i = j
      | _ -> false

    (* Prepares [e] as the object of a member access or as the callee of a
       call. Inside the declaring class, an event that has accessors stands
       for the delegate in its backing field. *)
    method private use_object (e : expression) =
      match e.node with
      | Member
          ( obj,
            _,
            ClassProperty
              ({ is_event = true; backing_field = Some field; _ } as p) )
        when Option.is_none (find_accessor p Get) && self#is_in_class obj ->
          e.node <- Member (obj, field.name, ClassVariable field);
          e.ty <- field.type_spec.ty
      | _ -> self#check_readable e

    (* The root of a "?." chain is an expression that can be NULL. *)
    method private check_chain_root (root : expression) =
      match root.ty with
      | Ref _ | IFace _ -> ()
      | _ ->
          compile_error "the object of ?. cannot be null" (ASTExpression root)

    (* Makes [expr] the access to the member [m] of [obj]. *)
    method private set_member (expr : expression) (obj : expression) name m =
      let set_variable (v : variable) =
        expr.node <-
          Member
            (obj, v.name, if v.is_const then ClassConst v else ClassVariable v);
        expr.ty <- v.type_spec.ty
      in
      match m with
      | MemberVar v -> set_variable v
      | MemberFunctions fs ->
          let f = List.hd_exn fs in
          expr.node <- Member (obj, name, ClassMethod f);
          expr.ty <- TyMethod (ft_of_fundecl f)
      | MemberProp { accessors = []; backing_field = Some field; _ }
        when self#is_in_class obj ->
          (* Inside the declaring class, an event without accessors is a
             delegate member. *)
          set_variable field
      | MemberProp ({ backing_field = Some field; _ } as p)
        when (match obj.node with This -> true | _ -> false)
             && Option.exists hook_property ~f:(phys_equal p) ->
          set_variable field
      | MemberProp p ->
          expr.node <- Member (obj, name, ClassProperty p);
          expr.ty <- property_type p
      | MemberTemplate key ->
          (* The type arguments make it a method. *)
          expr.node <- Member (obj, name, MethodTemplate key);
          expr.ty <- Void

    (* Checks the arguments of a call of the function [name], and returns
       them with the default values of the omitted arguments. If
       [name_as_function] is true, a string is the name of a function for an
       hll_func parameter. *)
    method private check_arguments (expr : expression) name
        ?(name_as_function = false) (s : signature) args =
      let node = ASTExpression expr in
      let nr_params = List.length s.params in
      let nr_args = List.length args in
      if nr_args > nr_params then arity_error name nr_params args node;
      let check_arg i a ((v : variable), t) =
        match (a, v.initval) with
        | Some a, _ ->
            let parent = ASTExpression a in
            (match (t, a.ty) with
            | HLLFunc, String when name_as_function -> ()
            | Ref (Array _ as ty), _ when is_array_literal a ->
                check_array_literal ctx parent ty a
            | VarRef ty, _ -> ref_type_check parent ty a
            | Ref ty, _ ->
                (* AIN v11+ passes a temporary value by reference. *)
                if ctx.version < 1100 then check_referenceable ctx a parent;
                ref_type_check parent ty a
            | _ -> check_funarg_or_return ctx parent t a);
            Some a
        | None, Some e ->
            (* NOTE: `e` may be from another file that has not yet been type-checked. *)
            Some e
        | None, None ->
            if i < nr_args then
              compile_error (sprintf "Missing argument #%d" i) node
            else arity_error name nr_params args node
      in
      let args = args @ List.init (nr_params - nr_args) ~f:(fun _ -> None) in
      List.map3_exn
        (List.init nr_params ~f:(fun i -> i))
        args
        (List.zip_exn s.params s.types)
        ~f:check_arg

    method private type_ident (expr : expression) name =
      match resolve ctx self#envs name with
      | ResolvedLocal v ->
          expr.node <- Ident (name, LocalVariable v);
          expr.ty <- variable_value_type v
      | ResolvedCaptured (depth, v) ->
          expr.node <- Ident (name, CapturedVariable (depth, v));
          expr.ty <- variable_value_type v
      | ResolvedGlobal g ->
          let ident_type =
            if g.is_const then GlobalConstant g else GlobalVariable g
          in
          expr.node <- Ident (name, ident_type);
          expr.ty <- g.type_spec.ty
      | ResolvedFunction f ->
          expr.node <- Ident (name, FunctionName name);
          expr.ty <- TyFunction (ft_of_fundecl f)
      | ResolvedMember (s, m) ->
          let this =
            make_expr ~ty:(Ref (Struct (s.name, s.index))) ~loc:expr.loc This
          in
          self#set_member expr this name m
      | ResolvedLibrary l ->
          expr.node <- Ident (name, HLLName l);
          expr.ty <- Void
      | ResolvedSystem ->
          expr.node <- Ident ("system", System);
          expr.ty <- Void
      | ResolvedBuiltin builtin ->
          expr.node <- Ident (name, BuiltinFunction builtin);
          expr.ty <- Void
      | ResolvedEnumValue (e, v) ->
          expr.node <- Ident (name, EnumValue (e, v));
          expr.ty <- EnumType (e.name, e.index)
      | ResolvedTemplate key ->
          (* The type arguments make it a function. *)
          expr.node <- Ident (name, TemplateName key);
          expr.ty <- Void
      | UnresolvedName -> undefined_variable_error name (ASTExpression expr)

    method private type_func_addr (expr : expression) name =
      match find_function ctx name with
      | Some f ->
          expr.node <- FuncAddr (name, Some f);
          expr.ty <- TyFunction (ft_of_fundecl f)
      | None -> (
          match Util.parse_qualified_name name with
          | None, name -> undefined_variable_error name (ASTExpression expr)
          | Some sname, name -> (
              match
                Option.bind (Hashtbl.find ctx.structs sname) ~f:(fun s ->
                    find_member ctx s name)
              with
              | Some (MemberVar v) ->
                  expr.node <- MemberAddr (sname, v);
                  expr.ty <- MemberPtr (sname, v.type_spec.ty)
              | Some (MemberFunctions _ | MemberProp _ | MemberTemplate _)
              | None ->
                  undefined_variable_error
                    (sname ^ "::" ^ name)
                    (ASTExpression expr)))

    method private type_unary (expr : expression) op (e : expression) =
      let node = ASTExpression expr in
      match op with
      | UPlus | UMinus ->
          type_check_numeric ctx node e;
          enum_to_int e;
          expr.ty <- e.ty
      | PreInc | PreDec | PostInc | PostDec ->
          let property =
            match e.node with
            | Member (_, _, ClassProperty p) -> Some p
            | _ -> None
          in
          Option.iter property ~f:(fun p ->
              if is_ref_property p then
                compile_error
                  "Increment and decrement of a ref property are not supported"
                  node);
          check_lvalue ctx e node;
          type_check_numeric ctx node e;
          (match e.ty with Float -> type_error Int (Some e) node | _ -> ());
          Option.iter property ~f:(fun p ->
              (match op with
              | PostInc | PostDec ->
                  compile_error
                    "Postfix increment and decrement of a property are not \
                     supported"
                    node
              | _ -> ());
              self#check_readable e;
              if Option.is_none (find_accessor p Set) then
                compile_error ("No set accessor: " ^ p.name) node);
          expr.ty <- e.ty
      | LogNot -> (
          type_check ctx node Int e;
          enum_to_int e;
          match e.ty with
          | Bool when ctx.version >= 1200 -> expr.ty <- Bool
          | _ -> expr.ty <- Int)
      | BitNot ->
          type_check ctx node Int e;
          enum_to_int e;
          expr.ty <- Int

    method private type_binary (expr : expression) op (a : expression)
        (b : expression) =
      let node = ASTExpression expr in
      let check = type_check ctx node in
      let coerce_numerics = type_coerce_numerics ctx node in
      let maybe_deref = maybe_deref ctx in
      match op with
      | Plus -> (
          maybe_deref a;
          maybe_deref b;
          match a.ty with
          | String ->
              check String b;
              expr.ty <- a.ty
          | _ -> expr.ty <- coerce_numerics op a b)
      | Minus | Times | Divide -> expr.ty <- coerce_numerics op a b
      | LogOr | LogAnd | BitOr | BitXor | BitAnd | LShift | RShift ->
          maybe_deref a;
          maybe_deref b;
          check Int a;
          check Int b;
          enum_to_int a;
          enum_to_int b;
          expr.ty <- a.ty
      | Modulo ->
          maybe_deref a;
          maybe_deref b;
          (match a.ty with
          | String -> (
              (* TODO: check type matches format specifier if format string is a literal *)
              match b.ty with
              | Int | Float | Bool | LongInt | String -> ()
              | EnumType _ -> enum_to_int b
              | _ -> type_error Int (Some b) node)
          | Int | LongInt ->
              check Int b;
              enum_to_int b
          | _ -> type_error Int (Some a) node);
          expr.ty <- a.ty
      | Equal | NEqual ->
          maybe_deref a;
          maybe_deref b;
          (* NOTE: NULL is not allowed on lhs *)
          (match (a.ty, b.ty) with
          | String, _ -> check String b
          | FuncType (Some (_, ft_i)), FuncType (Some (_, ft_j)) ->
              if ft_i <> ft_j then type_error a.ty (Some b) node
          | FuncType (Some (ft_name, _)), TyFunction f ->
              let ft = Hashtbl.find_exn ctx.functypes ft_name in
              if not (ft_compatible (ft_of_fundecl ft) f) then
                type_error a.ty (Some b) node
          | FuncType _, NullType -> b.ty <- a.ty
          | _ -> coerce_numerics op a b |> ignore);
          expr.ty <- Int
      | LT | GT | LTE | GTE ->
          maybe_deref a;
          maybe_deref b;
          (match a.ty with
          | String -> check String b
          | _ -> coerce_numerics op a b |> ignore);
          expr.ty <- Int
      | RefEqual | RefNEqual ->
          (match (a.ty, a.node, b.node) with
          | Option _, NullCond _, Null ->
              (* Tells whether the chain has a value. *)
              ()
          | Option t, _, Null when is_scalar t ->
              (* The option is a reference to its value, or NULL. *)
              a.node <-
                NullCoalesce
                  (clone_expr a, make_expr ~ty:(Ref t) ~loc:b.loc Null);
              a.ty <- Ref t;
              b.ty <- Ref t
          | (IFace _ | Option _), _, _ ->
              (* An interface value refers to an object. *)
              maybe_deref b;
              check a.ty b
          | _, (Ident _ | Member (_, _, ClassVariable _)), _ ->
              check_ref_assign ctx node a b
          | Ref t, _, _ ->
              check_referenceable ctx b node;
              ref_type_check node t b
          | _ -> not_an_lvalue_error a node);
          expr.ty <- Int

    (* Checks the assignment of [rhs] to a location of the type of [lhs]
       with the operator [op]. *)
    method private check_assign_op (expr : expression) op (lhs : expression)
        (rhs : expression) =
      let node = ASTExpression expr in
      let check = type_check ctx node in
      match (lhs.ty, op) with
      | _, EqAssign -> check_assign ctx node lhs.ty rhs
      | String, PlusAssign -> check String rhs
      | Delegate dg, (PlusAssign | MinusAssign) ->
          check_delegate_compatible ctx node dg rhs
      | EnumType _, (PlusAssign | MinusAssign | TimesAssign | DivideAssign) ->
          (* The operation is on int. *)
          type_check_numeric ctx node rhs;
          enum_to_int rhs;
          convert_numeric node Int rhs
      | _, (PlusAssign | MinusAssign | TimesAssign | DivideAssign) ->
          type_check_numeric ctx node lhs;
          type_check_numeric ctx node rhs;
          enum_to_int rhs;
          convert_numeric node lhs.ty rhs;
          check lhs.ty rhs
      | ( _,
          ( ModuloAssign | OrAssign | XorAssign | AndAssign | LShiftAssign
          | RShiftAssign ) ) ->
          check Int lhs;
          check Int rhs;
          enum_to_int rhs
      | _, CharAssign -> compiler_bug "unexpected CharAssign" (Some node)

    (* Checks the assignment to the property [p]. [target] is the member
       access. *)
    method private check_property_assign (expr : expression) op
        (target : expression) (p : property) (rhs : expression) =
      let node = ASTExpression expr in
      let no_accessor kind =
        compile_error (sprintf "No %s accessor: %s" kind p.name) node
      in
      let has kind = Option.is_some (find_accessor p kind) in
      if has Add || has Remove then (
        (* The add and remove accessors of an event return nothing. *)
        (match op with
        | PlusAssign -> if not (has Add) then no_accessor "add"
        | MinusAssign -> if not (has Remove) then no_accessor "remove"
        | _ -> no_accessor "set");
        self#check_assign_op expr op target rhs;
        expr.ty <- Void)
      else if has Set then (
        (if is_ref_property p then
           match op with
           | EqAssign ->
               compile_error "Use <- to assign to a ref property." node
           | _ ->
               compile_error
                 "Compound assignment to a ref property is not supported" node);
        (match op with
        | EqAssign -> ()
        | _ -> (
            if not (has Get) then no_accessor "get";
            match target.ty with
            | Int | Bool | LongInt | Float | EnumType _ | String -> ()
            | _ ->
                compile_error
                  "Compound assignment to a property is not supported" node));
        self#check_assign_op expr op target rhs;
        expr.ty <- rhs.ty)
      else
        (* The assignment is to the object that the get accessor refers
           to. *)
        match find_accessor p Get with
        | Some { func = { return = { ty = Ref _; _ }; _ }; _ } ->
            self#check_assign_op expr op target rhs;
            expr.ty <- rhs.ty
        | _ -> no_accessor "set"

    method private type_assign (expr : expression) op (lhs : expression)
        (rhs : expression) =
      let node = ASTExpression expr in
      (* "a?.m = v" assigns to the member if a is not NULL. *)
      let target =
        match lhs.node with NullCond (_, body) -> body | _ -> lhs
      in
      check_lvalue ctx lhs node;
      maybe_deref ctx target;
      lhs.ty <- target.ty;
      maybe_deref ctx rhs;
      (match (op, target) with
      | EqAssign, { ty = IFace _; _ }
      | ( EqAssign,
          {
            node =
              Ident
                ( _,
                  ( LocalVariable { is_cast_var = true; _ }
                  | CapturedVariable (_, { is_cast_var = true; _ }) ) );
            _;
          } ) ->
          compile_error "Use <- to assign to an interface reference." node
      | _ -> ());
      match target.node with
      | Member
          ( obj,
            _,
            ClassProperty
              { is_event = true; accessors = []; backing_field = Some field; _ }
          )
        when match op with PlusAssign | MinusAssign -> true | _ -> false -> (
          target.node <- Member (obj, field.name, ClassVariable field);
          self#check_assign_op expr op target rhs;
          match (target.ty, rhs.ty) with
          | Delegate _, (TyMethod _ | String) -> expr.ty <- Void
          | _ -> expr.ty <- rhs.ty)
      | Member (_, _, ClassProperty p) ->
          self#check_property_assign expr op target p rhs
      | _ -> (
          self#check_assign_op expr op target rhs;
          (* If lhs is a string subscript access, change the operator to CharAssign *)
          (match (op, lhs.node) with
          | EqAssign, Subscript ({ ty = String; _ }, _) ->
              expr.node <- Assign (CharAssign, lhs, rhs)
          | _ -> ());
          (* XXX: Nothing is left on stack after assigning method to delegate *)
          match (target.ty, rhs.ty) with
          | Delegate _, (TyMethod _ | String) -> expr.ty <- Void
          | _ -> expr.ty <- rhs.ty)

    method private type_member (expr : expression) (obj : expression) name =
      let node = ASTExpression expr in
      self#use_object obj;
      match obj.node with
      (* system function *)
      | Ident (_, System) -> (
          match Bytecode.syscall_of_string name with
          | Some sys ->
              expr.node <- Member (obj, name, SystemFunction sys);
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error ("system." ^ name) node)
      (* HLL function *)
      | Ident (lib_name, HLLName lib) -> (
          match find_hll_function lib name with
          | Some _ ->
              expr.node <- Member (obj, name, HLLFunction (lib, name));
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error (lib_name ^ "." ^ name) node)
      (* built-in methods *)
      | _ when is_builtin obj.ty -> (
          match resolve_builtin ctx obj name with
          | Some builtin ->
              expr.node <- Member (obj, name, builtin);
              expr.ty <- TyFunction ([], Void)
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error name node)
      (* function of an enum *)
      | _
        when match obj.ty with
             | EnumType _ | Ref (EnumType _) -> true
             | _ -> false -> (
          maybe_deref ctx obj;
          let e =
            match obj.ty with
            | EnumType (name, _) -> Hashtbl.find_exn ctx.enums name
            | _ -> compiler_bug "not an enum" (Some node)
          in
          match
            List.find e.functions ~f:(fun f ->
                String.equal f.name (e.name ^ "@" ^ name))
          with
          | Some f ->
              expr.node <- Member (obj, name, EnumFunction f);
              expr.ty <- TyFunction (ft_of_fundecl f)
          | None -> undefined_variable_error (e.name ^ "." ^ name) node)
      (* member variable OR method *)
      | _ -> (
          let struc =
            Hashtbl.find_exn ctx.structs (type_check_member_lhs ctx node obj)
          in
          (* A private member is used by the functions of its class. *)
          let access_check () =
            match self#env#current_function with
            | Some { class_index = Some i; _ } when i = struc.index -> ()
            | _ ->
                compile_error
                  (sprintf "%s::%s is not public" struc.name name)
                  node
          in
          match (find_member ctx struc name, expr.node) with
          | Some m, _ ->
              let is_private =
                match m with
                | MemberVar v -> v.is_private
                | MemberFunctions fs -> (List.hd_exn fs).is_private
                | MemberProp p -> p.is_private
                | MemberTemplate key ->
                    List.exists
                      (Hashtbl.find_multi ctx.templates.function_templates key)
                      ~f:(fun e -> (entry_fundecl e).is_private)
              in
              if is_private then access_check ();
              self#set_member expr obj name m
          (* A reference that a compiler pass has resolved: a backing field
             or a hook, which have no name in the class. *)
          | None, Member (_, _, ClassVariable v) -> expr.ty <- v.type_spec.ty
          | None, Member (_, _, ClassMethod f) ->
              expr.ty <- TyMethod (ft_of_fundecl f)
          | None, _ ->
              (* TODO: separate error type for this? *)
              undefined_variable_error (struc.name ^ "." ^ name) node)

    (* In AIN v11+, "new C(args)" calls a constructor that the class
       declares, with the default values of the omitted arguments. A class
       that declares no constructor takes no arguments. In AIN v11, the
       parentheses take no arguments. "new C()" and "new C" make the same
       object, and differ only in the code. *)
    method private type_new_call (expr : expression) (e : expression)
        (ts : type_specifier) args =
      let node = ASTExpression expr in
      let constructors name =
        List.filter (find_functions ctx (name ^ "@0")) ~f:is_constructor
      in
      match ts.ty with
      | Struct (name, _)
        when ctx.version >= 1200 || (ctx.version >= 1100 && List.is_empty args)
        -> (
          match constructors name with
          | [] -> (
              if not (List.is_empty args) then arity_error name 0 args node;
              (* "new C()" calls the initializer C@0 that the compiler makes
                 as the constructor of the struct table. *)
              match find_functions ctx (name ^ "@0") with
              | [ f ] ->
                  e.ty <- Ref ts.ty;
                  expr.node <- Call (e, [], ConstructorCall f);
                  expr.ty <- Ref ts.ty
              | _ ->
                  expr.node <- New ts;
                  self#type_new expr ts)
          | fs ->
              let f, s =
                select_overload name
                  (List.map fs ~f:(fun f -> (f, signature_of f)))
                  args node
              in
              let args = self#check_arguments expr name s args in
              e.ty <- Ref ts.ty;
              expr.node <- Call (e, args, ConstructorCall f);
              expr.ty <- Ref ts.ty)
      | _ when List.is_empty args ->
          expr.node <- New ts;
          self#type_new expr ts
      | _ when ctx.version < 1200 ->
          compile_error "new with arguments requires AIN version 12 or later"
            node
      | _ -> type_error (Struct ("", -1)) None node

    method private type_new (expr : expression) (ts : type_specifier) =
      let node = ASTExpression expr in
      match ts.ty with
      | Struct (name, _) ->
          if Declarations.needs_constructor_arguments ctx name then
            compile_error (name ^ " has no constructor without parameters") node;
          expr.ty <- Ref ts.ty
      | _ -> type_error (Struct ("", -1)) None node

    (* The templates of the template reference [e] that take [type_args]. *)
    method private template_candidates (e : expression) type_args =
      let key =
        match e.node with
        | Ident (_, TemplateName key) | Member (_, _, MethodTemplate key) -> key
        | _ -> compile_error "not a template" (ASTExpression e)
      in
      let n = List.length type_args in
      match Declarations.function_templates ctx key n with
      | [] ->
          compile_error
            (sprintf "%s has no template with %d type arguments" key n)
            (ASTExpression e)
      | entries -> (key, entries)

    (* Makes [expr], the template reference [t] with [type_args], refer to the
       instance of the template [entry]. *)
    method private instantiate (expr : expression) (t : expression) entry
        type_args =
      let f =
        Declarations.function_instance ctx entry
          (List.map type_args ~f:(fun (ts : type_specifier) -> ts.ty))
          expr.loc
      in
      match t.node with
      | Member (obj, _, _) ->
          expr.node <- Member (obj, f.name, ClassMethod f);
          expr.ty <- TyMethod (ft_of_fundecl f)
      | _ ->
          let name = mangled_name f in
          expr.node <- Ident (name, FunctionName name);
          expr.ty <- TyFunction (ft_of_fundecl f)

    (* A template reference with type arguments is the instance of the
       template. If several templates take the type arguments, a call selects
       one of them. *)
    method private type_generic (expr : expression) (t : expression) type_args =
      match self#template_candidates t type_args with
      | _, [ entry ] -> self#instantiate expr t entry type_args
      | _ -> expr.ty <- Void

    method private type_call (expr : expression) (e : expression) args =
      match e.node with
      | Generic (t, type_args) ->
          let key, candidates = self#template_candidates t type_args in
          let entry, _ =
            select_overload key
              (List.map candidates ~f:(fun entry ->
                   let f =
                     Declarations.function_instance_signature ctx entry
                       (List.map type_args ~f:(fun (ts : type_specifier) ->
                            ts.ty))
                       e.loc
                   in
                   (entry, signature_of f)))
              args (ASTExpression expr)
          in
          self#instantiate e t entry type_args;
          self#type_call expr e args
      | _ -> self#type_function_call expr e args

    method private type_function_call (expr : expression) (e : expression) args
        =
      let node = ASTExpression expr in
      let is_delegate (e : expression) =
        match e.ty with Delegate _ | Ref (Delegate _) -> true | _ -> false
      in
      let set_call ?name_as_function (f : fundecl) s call_type =
        let args = self#check_arguments expr f.name ?name_as_function s args in
        (args, call_type, s.return)
      in
      let select name (fs : fundecl list) =
        fst
          (select_overload name
             (List.map fs ~f:(fun f -> (f, signature_of f)))
             args node)
      in
      let args, call_type, ty =
        match e.node with
        (* regular function call *)
        | Ident (_, FunctionName name) ->
            let f = select name (find_functions ctx name) in
            set_call f (signature_of f) (FunctionCall f)
        (* function of an enum, with the value as the first argument *)
        | Member (obj, _, EnumFunction f) ->
            let s = signature_of f in
            let s =
              {
                s with
                params = List.tl_exn s.params;
                types = List.tl_exn s.types;
              }
            in
            let args, call_type, ty = set_call f s (FunctionCall f) in
            (Some obj :: args, call_type, ty)
        (* built-in function call *)
        | Ident (_, BuiltinFunction builtin) ->
            let f = Builtin.fundecl_of_builtin ctx builtin Void (Some node) in
            set_call f (signature_of f) (BuiltinCall builtin)
        (* method call *)
        | Member (obj, name, ClassMethod f) ->
            let f =
              match find_functions ctx (mangled_name f) with
              | [] -> f
              | fs -> select name fs
            in
            e.node <- Member (obj, name, ClassMethod f);
            e.ty <- TyMethod (ft_of_fundecl f);
            set_call f (signature_of f) (MethodCall f)
        (* HLL call *)
        | Member (_, _, HLLFunction (lib, fun_name)) ->
            let f =
              select fun_name (Hashtbl.find_multi lib.functions fun_name)
            in
            let name_as_function =
              match args with Some a :: _ -> is_delegate a | _ -> false
            in
            set_call ~name_as_function f (signature_of f) (HLLCall (lib, f))
        (* system call *)
        | Member (_, _, SystemFunction sys) ->
            let f = Builtin.fundecl_of_syscall sys in
            set_call f (signature_of f) (SystemCall sys)
        (* built-in method call *)
        | Member (obj, _, BuiltinMethod builtin) ->
            let f = Builtin.fundecl_of_builtin ctx builtin obj.ty (Some node) in
            set_call f (signature_of f) (BuiltinCall builtin)
        (* built-in method call via HLL *)
        | Member (obj, fun_name, BuiltinHLL lib) ->
            let f, s =
              select_overload fun_name
                (List.map (Hashtbl.find_multi lib.functions fun_name)
                   ~f:(fun f -> (f, hll_method_signature obj.ty f)))
                args node
            in
            let args, call_type, ty =
              set_call ~name_as_function:(is_delegate obj) f s
                (HLLCall (lib, f))
            in
            (* An array of references to values that are not objects has no
               representation. *)
            (match ty with
            | Array (Ref (Struct _)) -> ()
            | Array (Ref t) ->
                compile_error
                  (sprintf "%s returns an array of ref %s" fun_name
                     (jaf_type_to_string t))
                  node
            | _ -> ());
            insert_rvalue_ref ctx obj;
            (Some obj :: args, call_type, ty)
        (* functype/delegate call *)
        | _ -> (
            self#use_object e;
            maybe_deref ctx e;
            match e.ty with
            | FuncType (Some (name, _)) ->
                let f = Hashtbl.find_exn ctx.functypes name in
                set_call f (signature_of f) (FuncTypeCall f)
            | Delegate (Some (name, _)) ->
                let f = Hashtbl.find_exn ctx.delegates name in
                set_call f (signature_of f) (DelegateCall f)
            | _ -> type_error (FuncType None) (Some e) node)
      in
      expr.node <- Call (e, args, call_type);
      expr.ty <- ty

    (* Gives the chain [expr] the type of its value. Only member accesses,
       subscripts, and calls of methods and library functions belong to a
       chain. *)
    method private type_null_cond (expr : expression) (body : expression) =
      let rec check_links (e : expression) =
        match e.node with
        | Call (callee, _, call_type) ->
            (match (call_type, callee.node) with
            | (BuiltinCall _ | DelegateCall _ | FuncTypeCall _), _
            | _, Member (_, _, EnumFunction _) ->
                let name =
                  match callee.node with
                  | Member (_, name, _) -> name
                  | _ -> expr_to_string callee
                in
                compile_error
                  (sprintf "%s cannot be called in a ?. chain" name)
                  (ASTExpression e)
            | _ -> ());
            check_links callee
        | Member (obj, _, _) | Subscript (obj, _) | Generic (obj, _) ->
            check_links obj
        | _ -> ()
      in
      check_links body;
      expr.ty <- chain_type body.ty

    method private type_null_coalesce (expr : expression) (a : expression)
        (b : expression) =
      let node = ASTExpression expr in
      (match a.ty with
      | Ref _ | IFace _ | Option _ -> ()
      | _ ->
          compile_error "the left operand of ?? cannot be null"
            (ASTExpression a));
      maybe_deref ctx a;
      maybe_deref ctx b;
      match (a.ty, b.ty) with
      | Option _, NullType ->
          compile_error "the default value of an option cannot be NULL"
            (ASTExpression b)
      | (Ref _ | Struct _ | IFace _ | Array _), NullType ->
          b.ty <- a.ty;
          expr.ty <- a.ty
      | Option t, Option t' ->
          (* The value is absent if both chains have no value. *)
          if not (type_equal t t') then type_error a.ty (Some b) node;
          expr.ty <- a.ty
      | (Option t | t), _ ->
          if not (jaf_type_equal t b.ty) then check_assign ctx node t b;
          expr.ty <- t

    method private type_ternary (expr : expression) (test : expression)
        (con : expression) (alt : expression) =
      let node = ASTExpression expr in
      type_check ctx node Int test;
      check_not_option con;
      check_not_option alt;
      (* A reference or NULL in a branch makes the result a reference to the
         object of a branch. *)
      let object_ref =
        match (con.ty, alt.ty) with
        | NullType, t | t, NullType ->
            Option.map (object_type t) ~f:(fun t -> (t, t))
        | Ref _, _ | _, Ref _ ->
            Option.both (object_type con.ty) (object_type alt.ty)
        | _ -> None
      in
      match object_ref with
      | Some (t, t') ->
          if not (type_equal t t') then type_error con.ty (Some alt) node;
          let set_null_type (e : expression) =
            match e.ty with NullType -> e.ty <- Ref t | _ -> ()
          in
          set_null_type con;
          set_null_type alt;
          expr.ty <- Ref t
      | None -> (
          (match (con.ty, alt.ty) with
          | Ref _, Ref _ -> ()
          | Ref _, _ -> maybe_deref ctx con
          | _, Ref _ -> maybe_deref ctx alt
          | _, _ -> ());
          (* A method becomes a delegate. NULL in a branch has the type of a
             method in the other branch. *)
          match (con.ty, alt.ty) with
          | TyMethod _, Delegate dg ->
              check_delegate_compatible ctx node dg con;
              expr.ty <- alt.ty
          | Delegate dg, TyMethod _ ->
              check_delegate_compatible ctx node dg alt;
              expr.ty <- con.ty
          | (TyMethod _ as t), NullType ->
              alt.ty <- t;
              expr.ty <- t
          | NullType, (TyMethod _ as t) ->
              con.ty <- t;
              expr.ty <- t
          | t, _ ->
              type_check ctx node t alt;
              expr.ty <- t)

    (* The type of an array literal without a context is the array of the
       type of its first element that is not NULL. *)
    method private type_array_literal (expr : expression) es =
      List.iter es ~f:check_not_option;
      let elem_t =
        List.find_map es ~f:(fun e ->
            match e.ty with NullType -> None | Ref t -> Some t | t -> Some t)
      in
      expr.ty <- Array (Option.value elem_t ~default:Void)

    (* Gives a type to [expr], whose subexpressions have types. *)
    method private type_expression (expr : expression) =
      let node = ASTExpression expr in
      match expr.node with
      | ConstInt _ -> expr.ty <- Int
      | ConstFloat _ -> expr.ty <- Float
      | ConstChar _ -> expr.ty <- Int
      | ConstString _ -> expr.ty <- String
      | Ident (name, _) -> self#type_ident expr name
      | FuncAddr (name, _) -> self#type_func_addr expr name
      | MemberAddr _ -> compiler_bug "unexpected MemberAddr" (Some node)
      | Unary (op, e) -> self#type_unary expr op e
      | Binary (op, a, b) -> self#type_binary expr op a b
      | Assign (op, lhs, rhs) -> self#type_assign expr op lhs rhs
      | Seq (e1, e2) ->
          check_not_array e1;
          check_not_option e2;
          expr.ty <- e2.ty
      | Ternary (test, con, alt) -> self#type_ternary expr test con alt
      | Cast (t, e) -> (
          maybe_deref ctx e;
          expr.ty <- t;
          match (t, e.ty) with
          | Struct _, IFace _ ->
              (* The value is the object, or NULL if the object is not of the
                 class. *)
              expr.ty <- Ref t
          | IFace _, IFace _ ->
              (* The value is NULL if the object is not of the type. *)
              ()
          | IFace (_, i), Struct (name, _) when implements ctx name i -> ()
          | _ -> if not (type_castable t e.ty) then type_error t (Some e) node)
      | Subscript (obj, i) -> (
          maybe_deref ctx obj;
          type_check ctx node Int i;
          match obj.ty with
          | Array t -> expr.ty <- t
          | String -> expr.ty <- Int
          | _ ->
              (* FIXME: Expected type here is array<?>|string *)
              let expected = Array Void in
              type_error expected (Some obj) node)
      | Member (obj, name, _) -> self#type_member expr obj name
      | Call (({ node = New ts; _ } as e), args, _) ->
          self#type_new_call expr e ts args
      | Call (e, args, _) -> self#type_call expr e args
      | New ts -> self#type_new expr ts
      | DummyRef _ -> compiler_bug "DummyRef in type checker" (Some node)
      | RvalueRef _ -> compiler_bug "RvalueRef in type checker" (Some node)
      | This -> (
          match self#env#current_class with
          | Some ty -> expr.ty <- Ref ty
          | None ->
              (* TODO: separate error type for this? *)
              undefined_variable_error "this" node)
      | Null -> expr.ty <- NullType
      | Lambda f -> expr.ty <- TyMethod (ft_of_fundecl f)
      | NullCond (_, body) -> self#type_null_cond expr body
      | ChainRoot -> (
          match chain_roots with
          | t :: _ -> expr.ty <- t
          | [] -> compiler_bug "chain root outside of a chain" (Some node))
      | NullCoalesce (a, b) -> self#type_null_coalesce expr a b
      | ArrayLiteral es -> self#type_array_literal expr es
      | Generic (t, type_args) -> self#type_generic expr t type_args
      | CondDecl _ -> expr.ty <- Bool
      | ToInterface _ -> ()

    (* An array value is not an expression statement, except for the value of
       a call and of an assignment in AIN v11+, and for an array literal in
       AIN v12. *)
    method private check_expression_statement (e : expression) =
      match e.node with
      | (Call _ | Assign (EqAssign, _, _)) when ctx.version >= 1100 -> ()
      | ArrayLiteral _ when ctx.version >= 1200 -> ()
      | _ -> check_not_array e

    method private type_return (stmt : statement) (e : expression option) =
      let node = ASTStatement stmt in
      match self#env#current_function with
      | None -> compiler_bug "return statement outside of function" (Some node)
      | Some f -> (
          if f.is_label then
            compile_error "cannot return from scenario function" node;
          match (f.return.ty, e) with
          | Ref (Array _ as ty), Some e when is_array_literal e ->
              check_array_literal ctx node ty e
          | Ref ty, Some e ->
              check_referenceable ctx e (ASTExpression e);
              ref_type_check node ty e
          | ty, Some e -> check_funarg_or_return ctx node ty e
          | Void, None -> ()
          | ty, None -> type_error ty None node)

    method! visit_foreach_variables fe =
      maybe_deref ctx fe.container;
      (match fe.container.ty with
      | Array t -> fe.elem.type_spec.ty <- VarRef t
      | _ -> type_error (Array Void) (Some fe.container) (ASTVariable fe.elem));
      Option.iter fe.index ~f:(fun v -> v.type_spec.ty <- Int);
      super#visit_foreach_variables fe

    method! visit_statement stmt =
      let node = ASTStatement stmt in
      self#catch_errors (fun () ->
          (match stmt.node with
          | RefAssign (lhs, rhs) ->
              self#visit_target lhs;
              self#visit_expression rhs
          | Return (Some e) -> self#visit_operand e
          | _ -> super#visit_statement stmt);
          match stmt.node with
          | EmptyStatement -> ()
          | Declarations _ -> ()
          | Expression ({ node = Ident (_, FunctionName _); _ } as e) ->
              (* rewrite bare function names at statement-level as function calls *)
              let expr =
                {
                  node = Call (e, [], UnresolvedCall);
                  ty = Untyped;
                  loc = e.loc;
                }
              in
              self#type_expression expr;
              stmt.node <- Expression expr
          | Expression e -> self#check_expression_statement e
          | Compound _ -> ()
          | Label _ -> ()
          | If (test, _, _) | While (test, _) | DoWhile (test, _) ->
              type_check ctx node Int test
          | For (_, test, inc, _) ->
              Option.iter ~f:(type_check ctx node Int) test;
              Option.iter ~f:check_not_array inc
          | ForEach _ -> ()
          | Goto _ -> ()
          | Continue -> ()
          | Break -> ()
          | Switch (expr, _) | Case expr -> (
              maybe_deref ctx expr;
              match expr.ty with
              | String -> ()
              | _ -> type_check ctx node Int expr)
          | Default -> ()
          | Return e -> self#type_return stmt e
          | Jump name -> (
              match find_function ctx name with
              | Some f when f.is_label -> ()
              | _ -> compile_error (name ^ " is not a scenario function") node)
          | Jumps e -> type_check ctx (ASTExpression e) String e
          | Message _ -> ()
          | RefAssign (lhs, rhs) -> check_ref_assign ctx node lhs rhs
          | ObjSwap (lhs, rhs) ->
              check_lvalue ctx lhs node;
              check_lvalue ctx rhs node;
              List.iter [ lhs; rhs ] ~f:(fun (e : expression) ->
                  match e.ty with
                  | Int | Float | Bool | LongInt | EnumType _ | String
                  | Struct _ | Array _ ->
                      ()
                  | t ->
                      compile_error
                        (sprintf "Values of type %s cannot be swapped"
                           (jaf_type_to_string t))
                        (ASTExpression e));
              type_check ctx node lhs.ty rhs)

    method! visit_variable var =
      let node = ASTVariable var in
      self#visit_type_specifier var.type_spec;
      List.iter var.array_dim ~f:self#visit_expression;
      Option.iter var.initval ~f:self#visit_operand;
      let nr_dims = List.length var.array_dim in
      (* Check that there is no initializer if array has explicit dimensions *)
      if nr_dims > 0 && Option.is_some var.initval then
        compile_error "Initializer provided for array with explicit dimensions"
          node;
      (* Check that number of dims matches rank of array *)
      if nr_dims > 0 && not (nr_dims = array_rank var.type_spec.ty) then
        compile_error "Number of array dimensions does not match array rank"
          node;
      (* Check that array dims are integers *)
      List.iter var.array_dim ~f:(fun e -> type_check ctx node Int e);
      (* Check initval matches declared type *)
      match (var.initval, var.type_spec.ty) with
      | _ when var.is_cast_var -> self#check_cast_var var
      | Some expr, Struct _ when is_class_cast expr ->
          compile_error "A class variable cannot hold an interface reference."
            node
      | Some expr, Ref (Array _ as ty) when is_array_literal expr ->
          check_array_literal ctx node ty expr
      | Some expr, Ref ty ->
          check_referenceable ctx expr node;
          maybe_deref ctx expr;
          ref_type_check node ty expr
      | Some expr, t -> check_assign ctx node t expr
      | None, _ -> (
          match var.kind with
          | LocalVar -> Declarations.check_default_constructor ctx var
          | Parameter | GlobalVar | ClassVar -> ())

    (* The variable of "var x = T(e)" or "e is T x" has the type T, which is
       a class or an interface. Its initializer casts an interface reference
       to T. *)
    method private check_cast_var (var : variable) =
      let node = ASTVariable var in
      let t = var.type_spec.ty in
      let name =
        match t with
        | Struct (name, _) | IFace (name, _) -> name
        | _ -> compile_error "not a class or an interface" node
      in
      match var.initval with
      | Some { node = Cast (t', { ty = IFace _; _ }); _ }
        when jaf_type_equal t' t ->
          ()
      | Some { node = Cast (t', e); _ } when jaf_type_equal t' t ->
          compile_error
            (Printf.sprintf
               "The value cast to %s must be an interface reference." name)
            (ASTExpression e)
      | _ ->
          compile_error
            (Printf.sprintf "%s is the name of a value, not a type to cast to."
               name)
            node

    (* The initializer of a member variable in its declaration is checked in
       the environment of a method of the class. *)
    method private visit_member_variable (v : variable) =
      match
        ( v.initval,
          Option.bind current_struct_name ~f:(Hashtbl.find ctx.structs) )
      with
      | Some _, Some s ->
          let f =
            {
              (Declarations.generated_declaration v.location "<initializer>"
                 Void [])
              with
              body = Some [];
              class_name = Some s.name;
              class_index = Some s.index;
            }
          in
          Stack.push env_stack (new environment (Some f));
          Exn.protect
            ~f:(fun () -> self#visit_variable v)
            ~finally:(fun () -> ignore (Stack.pop_exn env_stack : environment))
      | _ -> self#visit_variable v

    method! visit_struct_declaration d =
      match d with
      | MemberDecl ds ->
          self#visit_type_specifier ds.typespec;
          List.iter ds.vars ~f:self#visit_member_variable
      | _ -> super#visit_struct_declaration d

    (* In a hook of an auto-implemented property or event, the name of the
       property is its backing field. *)
    method! visit_property p =
      self#visit_type_specifier p.type_spec;
      Option.iter p.backing_field ~f:self#visit_member_variable;
      List.iter p.accessors ~f:(fun a ->
          let outer = hook_property in
          if Declarations.is_hook a then hook_property <- Some p;
          Exn.protect
            ~f:(fun () -> self#visit_fundecl a.func)
            ~finally:(fun () -> hook_property <- outer))

    method! visit_declaration decl =
      self#catch_errors (fun () ->
          (match decl with
          | FuncTypeDef _ when Ain.version_gte ctx.ain (6, 20) ->
              compile_error
                "functype is not supported in AIN version 6.20 or later"
                (ASTDeclaration decl)
          | DelegateDef _ when Ain.version_lt ctx.ain (6, 10) ->
              compile_error "delegate requires AIN version 6.10 or later"
                (ASTDeclaration decl)
          | _ -> ());
          super#visit_declaration decl)

    method! visit_fundecl f =
      super#visit_fundecl f;
      if String.equal f.name "main" then
        match (f.return.ty, f.params) with
        | Int, [] -> ()
        | _ ->
            compile_error "Invalid declaration of 'main' function"
              (ASTDeclaration (Function f))
      else if String.equal f.name "message" then
        match f.return.ty with
        | Void -> (
            match List.map f.params ~f:(fun v -> v.type_spec.ty) with
            | [ Int; Int; String ] -> ()
            | _ ->
                compile_error "Invalid declaration of 'message' function"
                  (ASTDeclaration (Function f)))
        | _ ->
            compile_error "invalid declaration of 'message' function"
              (ASTDeclaration (Function f))
  end

let check_types ctx decls =
  let visitor = new type_analyze_visitor ctx in
  visitor#visit_toplevel decls;
  visitor#errors

let check_types_exn ctx decls =
  let errors = check_types ctx decls in
  if not (List.is_empty errors) then raise_list errors
