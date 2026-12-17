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

open Common
open Base
open Jaf
open CompileError

type scope_kind = ScopeAnon | ScopeLoop | ScopeSwitch

(* Local variables of a function, ordered by index. *)
module Var = struct
  module T = struct
    type t = variable

    let compare (a : t) (b : t) = Option.compare Int.compare a.index b.index
    let sexp_of_t (v : t) = Sexp.Atom v.name
  end

  include T
  include Comparator.Make (T)
end

type var_set = (variable, Var.comparator_witness) Set.t

type scope = {
  (* variables allocated before entering the scope *)
  initial_vars : var_set;
  (* list of unresolved break statements *)
  mutable breaks : (statement * var_set) list;
  (* list of unresolved continue statements *)
  mutable continues : (statement * var_set) list;
}

type label_data = {
  (* list of variables allocated at the label *)
  mutable live_vars : var_set option;
  (* list of goto statements to the label *)
  mutable gotos : (statement * var_set) list;
}

(* The consumers that take a temporary object as a reference. *)
type consumer =
  | MemberObject (* the left-hand side of "." *)
  | ReferenceArgument
  | ReferenceAssignment (* "<-", and the initializer of a reference variable *)
  | ReferenceReturn
  | ForeachContainer

let temporary_description = function
  | MemberObject -> "【 . 】の左辺"
  | ReferenceArgument | ReferenceAssignment | ReferenceReturn | ForeachContainer
    ->
      "右辺値参照化用"

let local_variable ?(location = dummy_location) name ty =
  {
    name;
    location;
    array_dim = [];
    is_const = false;
    save_name = None;
    is_cast_var = false;
    is_private = false;
    kind = LocalVar;
    type_spec = { ty; location };
    initval = None;
    index = None;
  }

(* The function that a call calls, with the parameters. *)
let callee = function
  | FunctionCall f
  | MethodCall f
  | ConstructorCall f
  | HLLCall (_, f)
  | DelegateCall f
  | FuncTypeCall f ->
      Some f
  | UnresolvedCall | SystemCall _ | BuiltinCall _ -> None

let returns_reference (f : fundecl) =
  match f.return.ty with Ref _ | IFace _ -> true | _ -> false

(* The name of the function, if the call returns a reference or an interface
   value. *)
let returned_reference_name call_type =
  match callee call_type with
  | Some f when returns_reference f -> (
      match call_type with
      | FunctionCall _ | MethodCall _ -> Some (mangled_name f)
      | _ -> Some f.name)
  | _ -> None

(* An assignment to a property with a set, add, or remove accessor calls the
   accessor. Any other assignment to a property is an assignment to the
   object that the get accessor refers to. *)
let has_setter (p : property) =
  List.exists p.accessors ~f:(fun a ->
      match a.kind with Set | Add | Remove -> true | _ -> false)

(* The name of a type in the name of the temporary variable of an array
   literal. *)
let rec temporary_type_name = function
  | Array t -> "array<" ^ temporary_type_name t ^ ">"
  | Ref t -> "ref " ^ temporary_type_name t
  | t -> jaf_type_to_string t

(* True if the body of [f] refers to a local variable of a function that
   encloses [f], also in a lambda in the body. *)
let is_closure (f : fundecl) =
  let visitor =
    object
      inherit ivisitor as super

      (* The number of lambdas in [f] that enclose the expression. *)
      val mutable depth = 0
      val mutable found = false
      method found = found

      method! visit_expression e =
        match e.node with
        | Ident (_, CapturedVariable (d, _)) when d > depth -> found <- true
        | Lambda _ ->
            depth <- depth + 1;
            super#visit_expression e;
            depth <- depth - 1
        | _ -> super#visit_expression e
    end
  in
  List.iter (Option.value f.body ~default:[]) ~f:visitor#visit_statement;
  visitor#found

(* The AIN type of a local variable. The variable of "var x = C(e)" or
   "e is C x" holds an interface value. *)
let ain_variable_type (v : variable) =
  match v.type_spec.ty with
  | Struct (_, s) when v.is_cast_var -> Ain.Type.IFace s
  | t -> jaf_to_ain_type t

class variable_alloc_visitor ctx =
  object (self)
    inherit ivisitor as super
    val func_vars : variable list Stack.t = Stack.create ()

    (* The scopes of the current function. *)
    val mutable scopes = Stack.create ()
    val mutable labels = Hashtbl.create (module String)

    (* The number in the name of the next temporary variable of AIN v8 and
       earlier. *)
    val mutable dummy_seqno = 0

    method start_scope =
      Stack.push scopes
        { initial_vars = self#current_var_set; breaks = []; continues = [] }

    method end_scope kind =
      let scope = Stack.pop_exn scopes in
      let update_break_continue (stmt, vars) =
        stmt.delete_vars <- Set.elements (Set.diff vars scope.initial_vars)
      in
      (* function to transfer breaks to parent scope *)
      let carry_breaks () =
        match Stack.top scopes with
        | None -> (
            match scope.breaks with
            | [] -> ()
            | (stmt, _) :: _ ->
                compile_error "Unresolved break statement" (ASTStatement stmt))
        | Some parent -> parent.breaks <- List.append parent.breaks scope.breaks
      in
      (* function to transfer continues to parent scope *)
      let carry_continues () =
        match Stack.top scopes with
        | None -> (
            match scope.continues with
            | [] -> ()
            | (stmt, _) :: _ ->
                compile_error "Unresolved continue statement"
                  (ASTStatement stmt))
        | Some parent ->
            parent.continues <- List.append parent.continues scope.continues
      in
      match kind with
      | ScopeLoop ->
          List.iter scope.breaks ~f:update_break_continue;
          List.iter scope.continues ~f:update_break_continue
      | ScopeSwitch ->
          List.iter scope.breaks ~f:update_break_continue;
          carry_continues ()
      | ScopeAnon ->
          carry_breaks ();
          carry_continues ()

    method resolve_gotos =
      Hashtbl.iter labels ~f:(fun { live_vars; gotos } ->
          match live_vars with
          | Some label_vars ->
              List.iter gotos ~f:(fun (stmt, goto_vars) ->
                  (* variables which aren't in-scope at the target label should be deleted *)
                  stmt.delete_vars <-
                    Set.elements (Set.diff goto_vars label_vars))
          | None ->
              compile_error "Unresolved label"
                (ASTStatement (fst (List.last_exn gotos))));
      Hashtbl.clear labels

    method current_var_set =
      Set.of_list
        (module Var)
        (List.filter self#env#var_list ~f:(fun v -> Option.is_some v.index))

    method add_continue stmt =
      let scope = Stack.top_exn scopes in
      scope.continues <- (stmt, self#current_var_set) :: scope.continues

    method add_break stmt =
      let scope = Stack.top_exn scopes in
      scope.breaks <- (stmt, self#current_var_set) :: scope.breaks

    method add_label name stmt =
      Hashtbl.update labels name ~f:(function
        | None -> { live_vars = Some self#current_var_set; gotos = [] }
        | Some { live_vars = None; gotos } ->
            { live_vars = Some self#current_var_set; gotos }
        | Some _ -> compile_error "Duplicate label" (ASTStatement stmt))

    method add_goto name stmt =
      let d =
        Hashtbl.find_or_add labels name ~default:(fun _ ->
            { live_vars = None; gotos = [] })
      in
      d.gotos <- (stmt, self#current_var_set) :: d.gotos

    (* Gives [v] the next slot of the current function. A variable of two
       slots is followed by the variable "<void>". *)
    method add_var (v : variable) =
      let vars = Stack.pop_exn func_vars in
      let i = List.length vars in
      v.index <- Some i;
      Stack.push func_vars
        (if variable_slots v = 2 then
           let void =
             {
               (local_variable ~location:v.location "<void>" Void) with
               kind = v.kind;
               index = Some (i + 1);
             }
           in
           void :: v :: vars
         else v :: vars)

    method private add_temporary name ty =
      let v = local_variable name ty in
      self#add_var v;
      v

    (* A temporary variable of AIN v8 and earlier. It is a variable of the
       scope, and is released at the end of the scope. *)
    method private create_dummy_var name ty =
      let v =
        self#add_temporary
          (Printf.sprintf "<dummy : %s : %d>" name dummy_seqno)
          ty
      in
      self#env#push_var v;
      dummy_seqno <- dummy_seqno + 1;
      v

    (* Makes a temporary variable of AIN v11 and later hold the value of [e].
       The code generator releases the variable at the end of the full
       expression. *)
    method private hold description ty (e : expression) =
      let v = self#add_temporary ("<dummy : " ^ description ^ ">") ty in
      e.node <- DummyRef (v, clone_expr e)

    (* A call or a property that returns a reference or an interface value. *)
    method private hold_returned_reference (e : expression) =
      match e.node with
      | Call (_, _, call_type) -> (
          match returned_reference_name call_type with
          | Some name -> self#hold_returned name e
          | None -> ())
      | Member (_, _, ClassProperty p) -> (
          match find_accessor p Get with
          | Some { func; _ } when returns_reference func ->
              self#hold_returned (mangled_name func) e
          | _ -> ())
      | _ -> ()

    method private hold_returned name (e : expression) =
      let ty = match e.ty with (Ref _ | IFace _) as t -> t | t -> Ref t in
      self#hold (name ^ "の戻り値") ty e

    (* "new S" *)
    method private new_temporary (ts : type_specifier) =
      match ts.ty with
      | Struct (name, _) ->
          self#add_temporary ("<dummy : new " ^ name ^ ">") (Ref ts.ty)
      | _ ->
          compiler_bug "new of a type that is not a struct" (Some (ASTType ts))

    (* A temporary object that [consumer] takes as a reference. The body of a
       "?." chain holds its object in the path where the root is not NULL. *)
    method private hold_object consumer (e : expression) =
      match e.node with
      | RvalueRef inner | NullCond (_, inner) -> self#hold_object consumer inner
      | _ when Ownership.is_temporary_object e ->
          self#hold (temporary_description consumer) (Ref e.ty) e
      | _ -> ()

    (* The value of a conditional expression is the object of one of its
       branches, so each branch holds its own temporary object. *)
    method private hold_reference_argument (e : expression) =
      match e.node with
      | Ternary (_, a, b) ->
          self#hold_reference_argument a;
          self#hold_reference_argument b
      | _ -> self#hold_object ReferenceArgument e

    (* A value passed as a reference to a scalar in AIN v12. The temporary
       holds the value, and the argument is the location of the temporary. *)
    method private hold_scalar_argument (e : expression) =
      let value =
        match e.node with RvalueRef inner -> inner | _ -> clone_expr e
      in
      let ty = match value.ty with Ref t -> t | t -> t in
      let v = self#add_temporary "<dummy : 右辺値参照化用>" ty in
      e.node <- DummyRef (v, value)

    (* The arguments [args] passed to parameters of the types [types]. *)
    method private hold_arguments args types =
      if List.length args = List.length types then
        List.iter2_exn args types ~f:(fun arg t ->
            match (arg, t) with
            | Some a, Ref t when Ownership.is_object_type t ->
                self#hold_reference_argument a
            | ( Some
                  ({
                     node =
                       ( Ident
                           ( _,
                             ( LocalVariable _ | GlobalVariable _
                             | CapturedVariable _ ) )
                       | Member (_, _, ClassVariable _)
                       | Subscript _ | Null | DummyRef _ );
                     _;
                   } :
                    expression),
                _ ) ->
                ()
            | Some { node = Ternary _; ty = Ref _; _ }, _ -> ()
            | Some a, Ref (Int | Bool | Float | LongInt | EnumType _)
              when ctx.version >= 1200 ->
                self#hold_scalar_argument a
            | _ -> ())

    method! visit_expression expr =
      if ctx.version >= 1100 then self#visit_expression_v11 expr
      else self#visit_expression_v8 expr

    method private visit_expression_v8 expr =
      super#visit_expression expr;
      match expr.node with
      | Call (_, _, calltype) -> (
          match expr.ty with
          | Ref _ ->
              let varname =
                match calltype with
                | FunctionCall f | MethodCall f -> mangled_name f
                | _ ->
                    compiler_bug "variable_alloc_visitor: unexpected call type"
                      (Some (ASTExpression expr))
              in
              let v = self#create_dummy_var varname expr.ty in
              expr.node <- DummyRef (v, clone_expr expr)
          | _ -> ())
      | New ts ->
          let varname =
            match ts.ty with
            | Struct (name, _) -> name
            | _ ->
                compiler_bug "Non-struct type in new expression"
                  (Some (ASTExpression expr))
          in
          let v = self#create_dummy_var varname (Ref ts.ty) in
          expr.node <- DummyRef (v, clone_expr expr)
      | _ -> ()

    (* The temporary variables of an expression are allocated after the ones
       of its operands. *)
    method private visit_expression_v11 (expr : expression) =
      match expr.node with
      | DummyRef _ ->
          (* The receiver of an HLL method is also its first argument, and is
             visited again. *)
          ()
      | Call
          (({ node = New ts; _ } as obj), args, (ConstructorCall f as call_type))
        ->
          (* One temporary holds the new object and the call of its
             constructor. *)
          let v = self#new_temporary ts in
          List.iter args ~f:(Option.iter ~f:self#visit_expression);
          self#hold_arguments args (TypeRules.parameter_types f args);
          expr.node <-
            DummyRef (v, { expr with node = Call (obj, args, call_type) })
      | Assign (op, { node = Member (obj, _, ClassProperty p); _ }, rhs)
        when has_setter p ->
          self#visit_property_object obj;
          self#visit_expression rhs;
          (* A compound assignment and the add and remove accessors take
             values, which need no temporary variables. *)
          if Poly.equal op EqAssign then self#hold_setter_argument p rhs
      | Unary ((PreInc | PreDec), { node = Member (obj, _, ClassProperty _); _ })
        ->
          self#visit_property_object obj
      | Assign
          ( op,
            {
              node =
                NullCond (root, { node = Member (obj, _, ClassProperty p); _ });
              _;
            },
            rhs )
        when has_setter p ->
          self#visit_expression root;
          self#visit_property_object obj;
          self#visit_expression rhs;
          if Poly.equal op EqAssign then self#hold_setter_argument p rhs
      | _ -> (
          super#visit_expression expr;
          match expr.node with
          | Call (callee_expr, args, call_type) ->
              (match (callee_expr.node, call_type) with
              | Member (obj, _, _), MethodCall _ ->
                  self#hold_object MemberObject obj
              | _ -> ());
              Option.iter (callee call_type) ~f:(fun f ->
                  self#hold_arguments args (TypeRules.parameter_types f args));
              self#hold_returned_reference expr
          | Member (obj, _, ClassVariable _) ->
              self#hold_object MemberObject obj
          | Member (obj, _, ClassProperty _) ->
              self#hold_object MemberObject obj;
              self#hold_returned_reference expr
          | New ts ->
              let v = self#new_temporary ts in
              expr.node <- DummyRef (v, clone_expr expr)
          | NullCoalesce (a, b) -> self#hold_default a b
          | ArrayLiteral es ->
              (* The array is a variable of the block, and is released at the
                 end of the block. *)
              self#hold_elements expr es;
              let v =
                self#add_temporary
                  ("<dummy : new " ^ temporary_type_name expr.ty ^ ">")
                  expr.ty
              in
              self#env#push_var v;
              expr.node <- DummyRef (v, clone_expr expr)
          | _ -> ())

    (* The default value [b] of "a ?? b". Every path leaves a borrowed value
       if [a] is borrowed, so a new object of [b] is held. If [a] is the
       location of a scalar, the value of [b] is held in a variable of the
       type of [a] to make its location. "o ?? NULL" of an option is the
       location of a variable that holds the value of [o]. *)
    method private hold_default (a : expression) (b : expression) =
      let is_location (e : expression) =
        match e.node with
        | DummyRef (v, _)
        | NullCond
            (_, { node = DummyRef (v, _) | Member (_, _, ClassVariable v); _ })
          ->
            is_ref_scalar v.type_spec.ty
        | _ -> false
      in
      let rec value_type = function
        | Ref t | Option t -> value_type t
        | t -> t
      in
      match (a, b.ty) with
      | { node = Call _; ty = Option t; _ }, Ref _ ->
          self#hold (temporary_description ReferenceArgument) t a
      | _ ->
          if is_location a && is_scalar b.ty then
            let v = self#add_temporary "<dummy : 右辺値参照化用>" (value_type a.ty) in
            b.node <- DummyRef (v, clone_expr b)
          else if Ownership.is_borrowed a then
            self#hold_object ReferenceArgument b

    (* The object of a property that an assignment calls an accessor of. *)
    method private visit_property_object (obj : expression) =
      self#visit_expression obj;
      self#hold_object MemberObject obj

    (* The value assigned to a property is the argument of its set accessor.
       In AIN v12, the set accessor of a property declared without "ref"
       takes a copy of an object. A function or a method assigned to a
       delegate property makes a new delegate. *)
    method private hold_setter_argument (p : property) (rhs : expression) =
      match find_accessor p Set with
      | Some { func = { params = [ param ]; _ }; _ } -> (
          match (param.type_spec.ty, rhs.ty) with
          | Ref t, _
            when Ownership.is_object_type t && ctx.version >= 1200
                 && not (TypeRules.is_ref_property p) ->
              ()
          | (Ref (Delegate _) as t), (TyMethod _ | TyFunction _) ->
              self#hold (temporary_description ReferenceArgument) t rhs
          | t, _ -> self#hold_arguments [ Some rhs ] [ t ])
      | _ -> ()

    (* The elements of an array literal are passed as arguments of the
       element type. *)
    method private hold_elements (literal : expression) es =
      match literal.ty with
      | Array t ->
          self#hold_arguments
            (List.map es ~f:Option.some)
            (List.map es ~f:(fun _ -> t))
      | _ ->
          compiler_bug "array literal of a non-array type"
            (Some (ASTExpression literal))

    (* The temporary variables of the container live until the end of the
       statement. The variables are allocated in the order of the index, the
       element, and the container. *)
    method private visit_foreach stmt (fe : foreach) =
      let keyword = if fe.reverse then "foreach_r" else "foreach" in
      self#env#push;
      self#visit_expression fe.container;
      (match fe.container.node with
      | Call _ when ctx.version >= 1200 ->
          (* The container variable takes the new object. *)
          ()
      | _ -> self#hold_object ForeachContainer fe.container);
      self#start_scope;
      self#env#push;
      let index =
        match fe.index with
        | Some v ->
            self#env#push_var v;
            self#visit_variable v;
            v
        | None -> self#add_temporary ("<dummy : " ^ keyword ^ "文のインデックス>") Int
      in
      self#env#push_var fe.elem;
      self#visit_variable fe.elem;
      let container_type =
        match fe.container.ty with Ref _ as t -> t | t -> Ref t
      in
      let c =
        self#add_temporary ("<dummy : " ^ keyword ^ "文のコンテナ>") container_type
      in
      let container =
        { fe.container with node = DummyRef (c, clone_expr fe.container) }
      in
      self#visit_statement fe.body;
      self#env#pop;
      self#end_scope ScopeLoop;
      self#env#pop;
      stmt.node <- ForEach { fe with index = Some index; container }

    method! visit_statement stmt =
      match stmt.node with
      | ForEach fe when ctx.version >= 1100 -> self#visit_foreach stmt fe
      | RefAssign ({ node = Member (obj, _, ClassProperty p); _ }, rhs)
        when ctx.version >= 1100 ->
          self#visit_property_object obj;
          self#visit_expression rhs;
          self#hold_setter_argument p rhs
      | RefAssign
          ( {
              node =
                NullCond (root, { node = Member (obj, _, ClassProperty p); _ });
              _;
            },
            rhs )
        when ctx.version >= 1100 ->
          self#visit_expression root;
          self#visit_property_object obj;
          self#visit_expression rhs;
          self#hold_setter_argument p rhs
      | For (init, test, inc, body) ->
          (* The for-init declaration is in the enclosing scope, so break and
             continue do not release its variables. *)
          self#visit_statement init;
          self#start_scope;
          self#env#push;
          Option.iter test ~f:self#visit_expression;
          Option.iter inc ~f:self#visit_expression;
          self#visit_statement body;
          self#env#pop;
          self#end_scope ScopeLoop
      | _ -> self#visit_other_statement stmt

    method private visit_other_statement stmt =
      (match stmt.node with
      | Compound _ -> self#start_scope
      | While (_, _) | DoWhile (_, _) -> self#start_scope
      | ForEach _ -> self#start_scope
      | Switch (_, _) -> self#start_scope
      | Label name -> self#add_label name stmt
      | Goto name -> self#add_goto name stmt
      | Continue -> self#add_continue stmt
      | Break -> self#add_break stmt
      | _ -> ());
      super#visit_statement stmt;
      match stmt.node with
      | RefAssign (_, rhs) when ctx.version >= 1100 ->
          self#hold_object ReferenceAssignment rhs
      | Return
          (Some ({ node = Call _ | NullCond (_, { node = Call _; _ }); _ } as e))
        when ctx.version >= 1100 -> (
          match self#env#current_function with
          | Some { return = { ty = Ref _; _ }; _ } ->
              self#hold_object ReferenceReturn e
          | _ -> ())
      | Compound _ -> self#end_scope ScopeAnon
      | While (_, _) | DoWhile (_, _) -> self#end_scope ScopeLoop
      | ForEach _ -> self#end_scope ScopeLoop
      | Switch (_, _) -> self#end_scope ScopeSwitch
      | _ -> ()

    method! visit_variable v =
      match v.kind with
      | GlobalVar | ClassVar ->
          (* Their initializers are not in functions. *)
          ()
      | Parameter | LocalVar -> (
          if not v.is_const then self#add_var v;
          (match (v.kind, v.type_spec.ty, v.initval) with
          | LocalVar, Array _, Some ({ node = ArrayLiteral es; _ } as e)
            when ctx.version >= 1200 ->
              (* The elements are pushed to the array of the variable. *)
              List.iter es ~f:self#visit_expression;
              self#hold_elements e es
          | _ -> super#visit_variable v);
          match (v.kind, v.type_spec.ty, v.initval) with
          | LocalVar, Ref _, Some e when ctx.version >= 1100 ->
              self#hold_object ReferenceAssignment e
          | _ -> ())

    method! visit_fundecl f =
      if Option.is_some f.body then (
        let parent_labels = labels in
        labels <- Hashtbl.create (module String);
        Stack.push func_vars [];
        let conv_var index (v : variable) =
          let initval =
            match (v.kind, v.initval) with
            | Parameter, Some e -> (
                match e.node with
                | ConstInt i -> Some (Ain.Variable.Int (Int32.of_int_exn i))
                | ConstFloat f -> Some (Ain.Variable.Float f)
                | ConstString s -> Some (Ain.Variable.String s)
                | ConstChar s -> (
                    match Sjis.char_code s with
                    | Some c -> Some (Ain.Variable.Int (Int32.of_int_exn c))
                    | None ->
                        compile_error "Invalid character constant"
                          (ASTExpression e))
                | Null -> Some Ain.Variable.Void
                | _ ->
                    compiler_bug "non-constant default argument"
                      (Some (ASTVariable v)))
            | _ -> None
          in
          {
            (Ain.Variable.make ~index v.name (ain_variable_type v)) with
            initval;
          }
        in
        let add_vars vars (a_f : Ain.Function.t) =
          {
            a_f with
            vars = List.mapi vars ~f:conv_var;
            is_closure = is_closure f;
          }
        in
        (* A lambda has its own scopes. *)
        let parent_scopes = scopes in
        scopes <- Stack.create ();
        self#start_scope;
        super#visit_fundecl f;
        self#end_scope ScopeAnon;
        self#resolve_gotos;
        scopes <- parent_scopes;

        (* write updated fundecl to ain file *)
        let vars = List.rev (Stack.pop_exn func_vars) in
        (if not (f.is_label && Ain.version ctx.ain = 1) then
           match f.index with
           | Some index ->
               Ain.get_function_by_index ctx.ain index
               |> Layout.jaf_to_ain_function f
               |> add_vars vars |> Ain.write_function ctx.ain
           | None ->
               compiler_bug "Undefined function"
                 (Some (ASTDeclaration (Function f))));
        labels <- parent_labels)
  end

(* Returns the function that allocates the variables of a list of
   declarations. The declarations of a program are given to the same
   function, which numbers the temporary variables of AIN v8 and earlier in
   the whole program. *)
let allocator ctx =
  let visitor = new variable_alloc_visitor ctx in
  visitor#visit_toplevel

let allocate_variables ctx decls = allocator ctx decls
