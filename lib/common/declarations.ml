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

(* Registration puts the names of declarations in the tables of the context,
   and gives numbers to types. It does not read function bodies. *)

(* The type as it is written in the source. The declarations of a function are
   compared in this form, because registration can precede or follow the
   resolution of the other declaration. *)
let rec source_type = function
  | Struct (name, _) | FuncType (Some (name, _)) | Delegate (Some (name, _)) ->
      Unresolved name
  | IMainSystem -> Unresolved "IMainSystem"
  | Ref t -> Ref (source_type t)
  | Array t -> Array (source_type t)
  | VarRef t -> VarRef (source_type t)
  | t -> t

let same_signature (a : fundecl) (b : fundecl) =
  let source_ft f =
    let params, return = ft_of_fundecl f in
    (List.map params ~f:source_type, source_type return)
  in
  ft_compatible (source_ft a) (source_ft b)

(* Default argument values and access modifiers are specified in the
   declaration. The definition gets them from the declaration. *)
let inherit_declaration (decl : fundecl) (def : fundecl) =
  List.iter2_exn def.params decl.params ~f:(fun p d -> p.initval <- d.initval);
  def.is_private <- decl.is_private

(* Registers [f]. A function whose signature differs from the registered
   functions of the same name is a new overload if [can_overload] is true. *)
let register_function ?(can_overload = true) ctx (f : fundecl) =
  let name = mangled_name f in
  let node = ASTDeclaration (Function f) in
  let entries = Hashtbl.find_multi ctx.functions name in
  let entry =
    List.find entries ~f:(fun e -> same_signature f (entry_fundecl e))
  in
  match (entry, f.body) with
  | None, _ ->
      if
        (not (List.is_empty entries))
        && not (can_overload && ctx.version >= 1100)
      then compile_error "Function signature mismatch" node;
      Hashtbl.set ctx.functions ~key:name
        ~data:(entries @ [ new_function_entry f ])
  | Some { def = Some _; _ }, Some _ ->
      compile_error "Duplicate function definition" node
  | Some ({ def = None; decl } as entry), Some _ ->
      Option.iter decl ~f:(fun d ->
          List.iter f.params ~f:(fun p ->
              if Option.is_some p.initval then
                compile_error
                  "Default argument values must be specified in the declaration"
                  (ASTVariable p));
          inherit_declaration d f);
      entry.def <- Some f
  | Some { decl = Some _; _ }, None ->
      (* A repeated declaration adds nothing. *)
      ()
  | Some ({ decl = None; def } as entry), None ->
      Option.iter def ~f:(inherit_declaration f);
      entry.decl <- Some f

let register_global ctx decl (g : variable) =
  match Hashtbl.add ctx.globals ~key:g.name ~data:g with
  | `Duplicate ->
      compile_error "duplicate global definition" (ASTDeclaration decl)
  | `Ok -> ()

(* A type name is declared once, whatever the kinds of the types are. *)
let check_type_name ctx name node =
  if
    Hashtbl.mem ctx.structs name
    || Hashtbl.mem ctx.functypes name
    || Hashtbl.mem ctx.delegates name
  then compile_error (name ^ " is already declared") node

let member_kind_name = function
  | MemberVariable { is_const = true; _ } -> "a constant"
  | MemberVariable _ -> "a member variable"
  | MemberMethod -> "a method"
  | MemberProperty { is_event = true; _ } -> "an event"
  | MemberProperty _ -> "a property"

(* Adds the member [name] to the class. Only the overloads of a method share a
   name. *)
let add_member (s : jaf_struct) name member node =
  match (Hashtbl.find s.members name, member) with
  | None, _ -> Hashtbl.set s.members ~key:name ~data:member
  | Some MemberMethod, MemberMethod -> ()
  | Some (MemberVariable _), MemberVariable _ ->
      compile_error "duplicate member variable declaration" node
  | Some m, _ ->
      compile_error
        (Printf.sprintf "%s is already declared as %s" name (member_kind_name m))
        node

let is_hook (a : accessor) =
  match a.kind with
  | Preset | Postset | Post -> true
  | Get | Set | Add | Remove -> false

(* The rules of a property or event declaration that the syntax does not
   enforce. *)
let check_property ctx (p : property) =
  if ctx.version < 1100 then
    compile_error "properties and events require AIN version 11 or later"
      (ASTStructDecl (Property p));
  let kinds = Hash_set.Poly.create () in
  List.iter p.accessors ~f:(fun a ->
      let node = ASTDeclaration (Function a.func) in
      let name = accessor_kind_to_string a.kind in
      (match (a.kind, p.is_event) with
      | (Get | Set), false | (Add | Remove), true -> ()
      | (Preset | Postset), false | Post, true ->
          compile_error "hooks not yet supported" node
      | _ -> compile_error ("invalid accessor: " ^ name) node);
      match Hash_set.strict_add kinds a.kind with
      | Ok () -> ()
      | Error _ -> compile_error ("duplicate accessor: " ^ name) node);
  match List.filter p.accessors ~f:(fun a -> not (is_hook a)) with
  | [] -> ()
  | first :: rest ->
      List.iter rest ~f:(fun a ->
          if Bool.(a.is_auto <> first.is_auto) then
            compile_error
              "accessors with a body and accessors without a body in one \
               declaration"
              (ASTDeclaration (Function a.func)))

let register_struct ctx (s : structdecl) =
  check_type_name ctx s.name (ASTDeclaration (StructDef s));
  let unqualified_name = snd (Util.parse_qualified_name s.name) in
  let index = number_of_name ctx.struct_numbers s.name in
  let jaf_s = new_jaf_struct s.name s.loc index in
  Hashtbl.add_exn ctx.structs ~key:s.name ~data:jaf_s;
  let in_private = ref s.is_class in
  let register_method (f : fundecl) =
    f.class_name <- Some s.name;
    f.class_index <- Some index;
    f.is_private <- !in_private;
    register_function ctx f
  in
  let register_variable (v : variable) =
    v.is_private <- !in_private;
    add_member jaf_s v.name (MemberVariable v) (ASTVariable v)
  in
  List.iter s.decls ~f:(fun decl ->
      match decl with
      | AccessSpecifier Public -> in_private := false
      | AccessSpecifier Private -> in_private := true
      | Constructor f ->
          if not (String.equal f.name unqualified_name) then
            compile_error "constructor name doesn't match struct name"
              (ASTDeclaration (Function f));
          register_method f
      | Destructor f ->
          if not (String.equal f.name ("~" ^ unqualified_name)) then
            compile_error "destructor name doesn't match struct name"
              (ASTDeclaration (Function f));
          register_method f
      | Method f ->
          add_member jaf_s f.name MemberMethod (ASTStructDecl decl);
          register_method f
      | MemberDecl ds -> List.iter ds.vars ~f:register_variable
      | Property p ->
          check_property ctx p;
          p.is_private <- !in_private;
          add_member jaf_s p.name (MemberProperty p) (ASTStructDecl decl);
          List.iter p.accessors ~f:(fun a -> register_method a.func))

let register_declaration ctx decl =
  match decl with
  | Global ds -> List.iter ds.vars ~f:(register_global ctx decl)
  | GlobalGroup gg ->
      if ctx.version < 500 then
        compile_error "Global groups require AIN version 5 or later"
          (ASTDeclaration decl);
      List.iter gg.vardecls ~f:(fun ds ->
          List.iter ds.vars ~f:(register_global ctx (Global ds)))
  | Function ({ class_name = Some class_name; _ } as f) ->
      (* A generated method. *)
      Option.iter (Hashtbl.find ctx.structs class_name) ~f:(fun s ->
          add_member s f.name MemberMethod (ASTDeclaration decl));
      register_function ctx f
  | Function f -> (
      (* A definition of a method outside of its class defines a method that
         the class declares. *)
      let class_of_method =
        match Util.parse_qualified_name f.name with
        | None, _ -> None
        | Some qual, name ->
            Option.map (Hashtbl.find ctx.structs qual) ~f:(fun s -> (s, name))
      in
      match class_of_method with
      | None -> register_function ctx f
      | Some (s, name) ->
          f.name <- name;
          f.class_name <- Some s.name;
          f.class_index <- Some s.index;
          if not (Hashtbl.mem ctx.functions (mangled_name f)) then
            compile_error
              (f.name ^ " is not declared in class " ^ s.name)
              (ASTDeclaration decl);
          register_function ~can_overload:false ctx f)
  | FuncTypeDef f ->
      check_type_name ctx f.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.functypes ~key:f.name ~data:f;
      f.index <- Some (number_of_name ctx.functype_numbers f.name)
  | DelegateDef f ->
      check_type_name ctx f.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.delegates ~key:f.name ~data:f;
      f.index <- Some (number_of_name ctx.delegate_numbers f.name)
  | StructDef s -> register_struct ctx s
  | InterfaceDef _ ->
      compile_error "interfaces not yet supported" (ASTDeclaration decl)
  | Enum _ -> compile_error "enum types not yet supported" (ASTDeclaration decl)

let register ctx decls = List.iter decls ~f:(register_declaration ctx)

(* Unregistration removes what the registration of a declaration put in the
   tables. The numbers of types stay. The other declaration of a function stays
   in its entry. *)

let remove_if_same table name value =
  match Hashtbl.find table name with
  | Some v when phys_equal v value -> Hashtbl.remove table name
  | _ -> ()

let unregister_function ctx (f : fundecl) =
  Hashtbl.change ctx.functions (mangled_name f) ~f:(fun entries ->
      let remove = function Some d when phys_equal d f -> None | d -> d in
      let entries =
        List.filter (Option.value entries ~default:[]) ~f:(fun e ->
            e.decl <- remove e.decl;
            e.def <- remove e.def;
            Option.is_some e.decl || Option.is_some e.def)
      in
      if List.is_empty entries then None else Some entries)

let unregister_declaration ctx decl =
  let unregister_globals (ds : vardecls) =
    List.iter ds.vars ~f:(fun g -> remove_if_same ctx.globals g.name g)
  in
  match decl with
  | Global ds -> unregister_globals ds
  | GlobalGroup gg -> List.iter gg.vardecls ~f:unregister_globals
  | Function f -> unregister_function ctx f
  | FuncTypeDef f -> remove_if_same ctx.functypes f.name f
  | DelegateDef f -> remove_if_same ctx.delegates f.name f
  | StructDef s ->
      (match Hashtbl.find ctx.structs s.name with
      | Some jaf_s when phys_equal jaf_s.loc s.loc ->
          Hashtbl.remove ctx.structs s.name
      | _ -> ());
      List.iter s.decls ~f:(function
        | Constructor f | Destructor f | Method f -> unregister_function ctx f
        | Property p ->
            List.iter p.accessors ~f:(fun a -> unregister_function ctx a.func)
        | AccessSpecifier _ | MemberDecl _ -> ())
  | InterfaceDef _ | Enum _ -> ()

let unregister ctx decls = List.iter decls ~f:(unregister_declaration ctx)

(*
 * AST pass to resolve HLL-specific type aliases.
 *)
class hll_type_resolve_visitor =
  object
    inherit ivisitor

    method! visit_type_specifier ts =
      match ts.ty with
      | Unresolved "intp" -> ts.ty <- Ref Int
      | Unresolved "floatp" -> ts.ty <- Ref Float
      | Unresolved "stringp" -> ts.ty <- Ref String
      | Unresolved "boolp" -> ts.ty <- Ref Bool
      | _ -> ()
  end

(*
 * AST pass to resolve user-defined types (struct/enum/function types).
 *)
class type_resolve_visitor ctx =
  object (self)
    inherit ivisitor as super

    method resolve_type name node =
      match Hashtbl.find ctx.structs name with
      | Some s -> Struct (name, s.index)
      | None -> (
          match Hashtbl.find ctx.functypes name with
          | Some ft -> FuncType (Some (name, Option.value_exn ft.index))
          | None -> (
              match Hashtbl.find ctx.delegates name with
              | Some dg -> Delegate (Some (name, Option.value_exn dg.index))
              | None -> (
                  match name with
                  | "IMainSystem" -> IMainSystem
                  | _ -> compile_error ("Undefined type: " ^ name) node)))

    method! visit_type_specifier ts =
      let rec resolve t =
        match t with
        | Unresolved t -> self#resolve_type t (ASTType ts)
        | Ref t -> Ref (resolve t)
        | Array t -> Array (resolve t)
        | VarRef t -> VarRef (resolve t)
        | _ -> t
      in
      ts.ty <- resolve ts.ty

    (* A lambda belongs to the class of the enclosing function. *)
    method! visit_fundecl decl =
      (if decl.is_lambda then
         match self#env#current_function with
         | Some parent ->
             decl.class_name <- parent.class_name;
             decl.class_index <- parent.class_index
         | None -> ());
      super#visit_fundecl decl

    (* An accessor takes and returns an object by reference, whether the
       property is declared with ref or not. *)
    method! visit_property p =
      super#visit_property p;
      let by_reference (ts : type_specifier) =
        match ts.ty with
        | Struct _ | Array _ | Delegate _ -> ts.ty <- Ref ts.ty
        | _ -> ()
      in
      List.iter p.accessors ~f:(fun a ->
          match a.kind with
          | Get -> by_reference a.func.return
          | Set ->
              List.iter a.func.params ~f:(fun v -> by_reference v.type_spec)
          | Add | Remove | Preset | Postset | Post -> ())

    method! visit_declaration decl =
      (match decl with
      | Enum _ ->
          compile_error "enum types not yet supported" (ASTDeclaration decl)
      | _ -> ());
      super#visit_declaration decl
  end

(* Resolves the type specifiers in [decls]. All types that [decls] refer to
   must be registered. *)
let resolve ctx decls = (new type_resolve_visitor ctx)#visit_toplevel decls

let resolve_hll ctx decls =
  (new hll_type_resolve_visitor)#visit_toplevel decls;
  resolve ctx decls

let check_builtin_params builtin_type =
  (* All functions in HLL for a built-in type T must have a first argument of
     type ref T. *)
  List.iter ~f:(fun func ->
      match func.params with
      | [] ->
          compile_error "builtin HLL function must have at least one parameter"
            (ASTDeclaration (Function func))
      | param :: _ ->
          if not (jaf_type_equal param.type_spec.ty (Ref builtin_type)) then
            compile_error
              (Printf.sprintf "first parameter must be of type ref %s"
                 (jaf_type_to_string builtin_type))
              (ASTVariable param))

(* The functions of a library with the same name are overloads, and have
   different signatures. *)
let check_library ctx import_name (functions : fundecl list) =
  let seen = Hashtbl.create (module String) in
  List.iter functions ~f:(fun f ->
      let overloads = Hashtbl.find_multi seen f.name in
      if
        List.exists overloads ~f:(same_signature f)
        || ((not (List.is_empty overloads)) && ctx.version < 1100)
      then
        compile_error
          ("Duplicate HLL function: " ^ f.name)
          (ASTDeclaration (Function f));
      Hashtbl.add_multi seen ~key:f.name ~data:f);
  if ctx.version >= 800 then
    match import_name with
    | "Int" -> check_builtin_params Int functions
    | "Float" -> check_builtin_params Float functions
    | "String" -> check_builtin_params String functions
    | "Array" -> check_builtin_params (Array HLLParam) functions
    | "Delegate" -> check_builtin_params (Delegate None) functions
    | _ -> ()

(* Registers the library that the resolved declarations of a .hll file make,
   and returns it. *)
let register_library ctx decls ~hll_name ~import_name =
  let functions =
    List.map decls ~f:(function
      | Function f -> f
      | decl ->
          compiler_bug "unexpected declaration in .hll file"
            (Some (ASTDeclaration decl)))
  in
  check_library ctx import_name functions;
  let lib = new_library hll_name None functions in
  (match Hashtbl.add ctx.libraries ~key:import_name ~data:lib with
  | `Duplicate -> raise_message ("Duplicate HLL import name: " ^ import_name)
  | `Ok -> ());
  lib

let unregister_library ctx ~import_name (lib : library) =
  remove_if_same ctx.libraries import_name lib
