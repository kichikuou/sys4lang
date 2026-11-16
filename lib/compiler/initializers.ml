(* Copyright (C) 2024 kichikuou <KichikuouChrome@gmail.com>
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

(* Makes the functions that initialize variables: an initializer for each
   struct, and the initializer of the globals. An initializer allocates the
   arrays with dimensions. In AIN v12+, which has no initial values in its
   tables, it also assigns the initial values of the variables. The functions
   are registered and laid out as ordinary functions. *)

let make_stmt ?(loc = dummy_location) node = { node; delete_vars = []; loc }

(* Array.Alloc of AIN v11+ takes four dimensions. -1 fills the unused ones. *)
let array_alloc_stmt ctx (v : variable) =
  let var = make_expr (Ident (v.name, UnresolvedIdent)) in
  let func = make_expr (Member (var, "Alloc", UnresolvedMember)) in
  let dims =
    if ctx.version >= 1100 then
      v.array_dim
      @ List.init
          (4 - List.length v.array_dim)
          ~f:(fun _ -> make_expr (ConstInt (-1)))
    else v.array_dim
  in
  let call =
    make_expr
      (Call (func, List.map ~f:Option.some dims, BuiltinCall Bytecode.ArrayAlloc))
  in
  make_stmt (Expression call)

(* The statement that assigns the initial value of [v]. The initializer moves
   from the variable to the statement. A reference and an interface value are
   assigned with "<-". [lhs] refers to the variable. *)
let initializer_stmt ctx (v : variable) lhs =
  match v.initval with
  | Some e when ctx.version >= 1200 && not v.is_const ->
      v.initval <- None;
      let lhs = make_expr ~loc:v.location lhs in
      Some
        (make_stmt ~loc:v.location
           (match v.type_spec.ty with
           | Ref _ | IFace _ -> RefAssign (lhs, e)
           | _ -> Expression (make_expr ~loc:e.loc (Assign (EqAssign, lhs, e)))))
  | _ -> None

(* The statements that initialize [vars], in the order of the variables.
   [lhs] makes the expression that refers to a variable. *)
let initializer_stmts ctx (vars : variable list) ~lhs =
  List.filter_map vars ~f:(function
    | { array_dim = _ :: _; is_const = false; _ } as v ->
        Some (array_alloc_stmt ctx v)
    | v -> initializer_stmt ctx v (lhs v))

let make_function ?class_name ?class_index name body =
  {
    name;
    loc = dummy_location;
    return = { ty = Void; location = dummy_location };
    params = [];
    body = Some body;
    is_label = false;
    is_lambda = false;
    is_static = false;
    type_params = [];
    class_type_params = [];
    is_private = false;
    index = None;
    class_name;
    class_index;
  }

let has_constructor (s : structdecl) =
  List.exists s.decls ~f:(function Constructor _ -> true | _ -> false)

(* The function that initializes the members of a struct. If the struct
   declares a constructor, this is S@2, which the constructor calls. Otherwise
   this is the constructor S@0. *)
let struct_initializer ctx (s : structdecl) =
  make_function ~class_name:s.name
    ~class_index:(Hashtbl.find_exn ctx.structs s.name).index
    (if has_constructor s then "2" else "0")
    (initializer_stmts ctx (Layout.member_variables s) ~lhs:(fun v ->
         Member (make_expr This, v.name, ClassVariable v)))

(* A struct without a constructor needs no initializer if it has nothing to
   initialize and implements no interface. The initializer of a class that
   implements interfaces makes the table of their methods. *)
let is_needed (s : structdecl) (f : fundecl) =
  not
    (String.equal f.name "0"
    && Option.exists f.body ~f:List.is_empty
    && List.is_empty s.interfaces)

(* The function "0", which initializes the globals. *)
let global_initializer ctx decls =
  let globals =
    List.concat_map decls ~f:(function
      | Global ds -> ds.vars
      | GlobalGroup gg -> List.concat_map gg.vardecls ~f:(fun ds -> ds.vars)
      | _ -> [])
  in
  make_function "0"
    (initializer_stmts ctx globals ~lhs:(fun v ->
         Ident (v.name, UnresolvedIdent)))

(* The function "NULL", which is the entry 0 of the function table. *)
let null_function () = { (make_function "NULL" []) with index = Some 0 }

(* Inserts the call of S@2 at the beginning of each constructor body. *)
let insert_initializer_calls decls =
  let insert (f : fundecl) =
    Option.iter f.body ~f:(fun body ->
        let func = make_expr (Ident ("2", UnresolvedIdent)) in
        let call = make_expr (Call (func, [], UnresolvedCall)) in
        f.body <- Some (make_stmt (Expression call) :: body))
  in
  List.iter decls ~f:(function
    | StructDef s ->
        List.iter s.decls ~f:(function Constructor f -> insert f | _ -> ())
    | Function f when is_constructor f -> insert f
    | _ -> ())

(* The initializers of a program, in the order of their function indices. *)
let generate ctx decls =
  insert_initializer_calls decls;
  let struct_initializers =
    List.filter_map decls ~f:(function
      | StructDef s ->
          let f = struct_initializer ctx s in
          if is_needed s f then Some f else None
      | _ -> None)
  in
  let global = global_initializer ctx decls in
  if Option.exists global.body ~f:List.is_empty then struct_initializers
  else struct_initializers @ [ global ]
