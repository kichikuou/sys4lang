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

let temporary_description = function
  | MemberObject -> "【 . 】の左辺"
  | ReferenceArgument | ReferenceAssignment | ReferenceReturn -> "右辺値参照化用"

let local_variable ?(location = dummy_location) name ty =
  {
    name;
    location;
    array_dim = [];
    is_const = false;
    name2 = None;
    is_interface_decl = false;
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

(* The name of the function, if the call returns a reference or an interface
   value. *)
let returned_reference_name call_type =
  match callee call_type with
  | Some ({ return = { ty = Ref _ | IFace _; _ }; _ } as f) -> (
      match call_type with
      | FunctionCall _ | MethodCall _ -> Some (mangled_name f)
      | _ -> Some f.name)
  | _ -> None

(* The AIN type of a local variable. A variable declared by "interface x =
   C(e)" holds an interface value. *)
let ain_variable_type (v : variable) =
  match v.type_spec.ty with
  | Struct (_, s) when v.is_interface_decl -> Ain.Type.IFace s
  | t -> jaf_to_ain_type t

class variable_alloc_visitor ctx =
  object (self)
    inherit ivisitor as super
    val func_vars : variable list Stack.t = Stack.create ()
    val scopes = Stack.create ()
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

    (* A call that returns a reference or an interface value. *)
    method private hold_returned_reference (e : expression) =
      match e.node with
      | Call (_, _, call_type) -> (
          match returned_reference_name call_type with
          | Some name ->
              let ty =
                match e.ty with (Ref _ | IFace _) as t -> t | t -> Ref t
              in
              self#hold (name ^ "の戻り値") ty e
          | None -> ())
      | _ -> ()

    (* "new S" *)
    method private new_temporary (ts : type_specifier) =
      match ts.ty with
      | Struct (name, _) ->
          self#add_temporary ("<dummy : new " ^ name ^ ">") (Ref ts.ty)
      | _ ->
          compiler_bug "new of a type that is not a struct" (Some (ASTType ts))

    (* A temporary object that [consumer] takes as a reference. *)
    method private hold_object consumer (e : expression) =
      match e.node with
      | RvalueRef inner -> self#hold_object consumer inner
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

    method private hold_arguments args (params : variable list) =
      if List.length args = List.length params then
        List.iter2_exn args params ~f:(fun arg param ->
            match (arg, param.type_spec.ty) with
            | Some a, Ref t when Ownership.is_object_type t ->
                self#hold_reference_argument a
            | ( Some
                  ({
                     node =
                       ( Ident _
                       | Member (_, _, ClassVariable _)
                       | Subscript _ | Null | DummyRef _ );
                     _;
                   } :
                    expression),
                _ ) ->
                ()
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
          self#hold_arguments args f.params;
          expr.node <-
            DummyRef (v, { expr with node = Call (obj, args, call_type) })
      | _ -> (
          super#visit_expression expr;
          match expr.node with
          | Call (callee_expr, args, call_type) ->
              (match (callee_expr.node, call_type) with
              | Member (obj, _, _), MethodCall _ ->
                  self#hold_object MemberObject obj
              | _ -> ());
              Option.iter (callee call_type) ~f:(fun f ->
                  self#hold_arguments args f.params);
              self#hold_returned_reference expr
          | Member (obj, _, (ClassVariable _ | ClassProperty _)) ->
              self#hold_object MemberObject obj
          | New ts ->
              let v = self#new_temporary ts in
              expr.node <- DummyRef (v, clone_expr expr)
          | _ -> ())

    method! visit_statement stmt =
      (match stmt.node with
      | Compound _ -> self#start_scope
      | While (_, _) | DoWhile (_, _) -> self#start_scope
      | For (_, _, _, _) | ForEach _ -> self#start_scope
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
      | Return (Some ({ node = Call _; _ } as e)) when ctx.version >= 1100 -> (
          match self#env#current_function with
          | Some { return = { ty = Ref _; _ }; _ } ->
              self#hold_object ReferenceReturn e
          | _ -> ())
      | Compound _ -> self#end_scope ScopeAnon
      | While (_, _) | DoWhile (_, _) -> self#end_scope ScopeLoop
      | For (_, _, _, _) | ForEach _ -> self#end_scope ScopeLoop
      | Switch (_, _) -> self#end_scope ScopeSwitch
      | _ -> ()

    method! visit_variable v =
      match v.kind with
      | GlobalVar | ClassVar ->
          (* Their initializers are not in functions. *)
          ()
      | Parameter | LocalVar -> (
          if not v.is_const then self#add_var v;
          super#visit_variable v;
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
          { a_f with vars = List.mapi vars ~f:conv_var }
        in
        self#start_scope;
        super#visit_fundecl f;
        self#end_scope ScopeAnon;
        self#resolve_gotos;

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
