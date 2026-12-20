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
   resolution of the other declaration. A name with type arguments is the name
   of the instance. The type of an interface value is written "ref I". *)
let rec source_type = function
  | Struct (name, _)
  | EnumType (name, _)
  | FuncType (Some (name, _))
  | Delegate (Some (name, _)) ->
      Unresolved name
  | IFace (name, _) -> Ref (Unresolved name)
  | IMainSystem -> Unresolved "IMainSystem"
  | UnresolvedGeneric (name, args) ->
      Unresolved (Template.instance_name name args)
  | Ref t -> Ref (source_type t)
  | Array t -> Array (source_type t)
  | VarRef t -> VarRef (source_type t)
  | Option t -> Option (source_type t)
  | t -> t

let same_signature (a : fundecl) (b : fundecl) =
  let source_ft f =
    let params, return = ft_of_fundecl f in
    (List.map params ~f:source_type, source_type return)
  in
  ft_compatible (source_ft a) (source_ft b)

(* True if [a] and [b] have the same parameter types, when "ref" is removed
   from the parameter types. *)
let same_params_except_ref (a : fundecl) (b : fundecl) =
  let source_params (f : fundecl) =
    List.map f.params ~f:(fun p -> strip_ref (source_type p.type_spec.ty))
  in
  List.equal jaf_type_equal (source_params a) (source_params b)

(* Default argument values and access modifiers are specified in the
   declaration. The definition gets them from the declaration. *)
let inherit_declaration (decl : fundecl) (def : fundecl) =
  List.iter2_exn def.params decl.params ~f:(fun p d -> p.initval <- d.initval);
  def.is_private <- decl.is_private;
  def.is_static <- decl.is_static

(* Adds [f] to the overloads of [name] in [table]. [same] tells if two
   records are the declaration and the definition of one function, and
   [same_params_except_ref] if they have the same parameter types without
   "ref". A function that is not the same as the others is a new overload if
   [can_overload] is true and no other overload has the same parameter types
   without "ref". *)
let add_function table name ~same ~same_params_except_ref ~can_overload
    (f : fundecl) =
  let node = ASTDeclaration (Function f) in
  let entries = Hashtbl.find_multi table name in
  let entry = List.find entries ~f:(fun e -> same f (entry_fundecl e)) in
  match (entry, f.body) with
  | None, _ ->
      if (not (List.is_empty entries)) && not can_overload then
        compile_error "Function signature mismatch" node;
      if
        List.exists entries ~f:(fun e ->
            same_params_except_ref f (entry_fundecl e))
      then
        compile_error
          (f.name
         ^ " conflicts with an overload that differs only in ref or return type"
          )
          node;
      Hashtbl.set table ~key:name ~data:(entries @ [ new_function_entry f ])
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

(* Registers [f]. Functions of the same name are overloads in AIN v11+. *)
let register_function ?(can_overload = true) ctx (f : fundecl) =
  add_function ctx.functions (mangled_name f) ~same:same_signature
    ~same_params_except_ref
    ~can_overload:(can_overload && ctx.version >= 1100)
    f

(* The key of a function template or a method template in the template
   table. *)
let template_key (f : fundecl) =
  match f.class_name with Some c -> c ^ "::" ^ f.name | None -> f.name

let register_function_template ?(can_overload = true) ctx (f : fundecl) =
  add_function ctx.templates.function_templates (template_key f)
    ~same:Template.same_signature
    ~same_params_except_ref:Template.same_params_except_ref ~can_overload f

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
    || Hashtbl.mem ctx.enums name
    || Hashtbl.mem ctx.templates.classes name
    || Hashtbl.mem ctx.templates.delegates name
  then compile_error (name ^ " is already declared") node

let member_kind_name = function
  | MemberVariable { is_const = true; _ } -> "a constant"
  | MemberVariable _ -> "a member variable"
  | MemberMethod -> "a method"
  | MemberStaticMethod -> "a static method"
  | MemberProperty { is_event = true; _ } -> "an event"
  | MemberProperty _ -> "a property"
  | MemberMethodTemplate _ -> "a method template"

(* Adds the member [name] to the class. Only the overloads of a method or of
   a method template share a name. *)
let add_member (s : jaf_struct) name member node =
  match (Hashtbl.find s.members name, member) with
  | None, _ -> Hashtbl.set s.members ~key:name ~data:member
  | Some MemberMethod, MemberMethod
  | Some MemberStaticMethod, MemberStaticMethod
  | Some (MemberMethodTemplate _), MemberMethodTemplate _ ->
      ()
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
let check_property ctx ~in_interface (p : property) =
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
          if ctx.version < 1200 then
            compile_error "hooks require AIN version 12 or later" node;
          if in_interface then compile_error ("invalid accessor: " ^ name) node;
          if a.is_auto then compile_error ("missing body of " ^ name) node
      | _ -> compile_error ("invalid accessor: " ^ name) node);
      if in_interface && not a.is_auto then
        compile_error "accessor body in an interface" node;
      match Hash_set.strict_add kinds a.kind with
      | Ok () -> ()
      | Error _ -> compile_error ("duplicate accessor: " ^ name) node);
  let accessors, hooks =
    List.partition_tf p.accessors ~f:(fun a -> not (is_hook a))
  in
  match accessors with
  | [] -> ()
  | first :: rest ->
      List.iter rest ~f:(fun a ->
          if Bool.(a.is_auto <> first.is_auto) then
            compile_error
              "accessors with a body and accessors without a body in one \
               declaration"
              (ASTDeclaration (Function a.func)));
      (* Only auto-implemented accessors call the hooks. *)
      if not first.is_auto then
        List.iter hooks ~f:(fun a ->
            compile_error "hook of a property with accessor bodies"
              (ASTDeclaration (Function a.func)))

(* A template is a declaration with type parameters. *)
let is_template_function (f : fundecl) =
  not (List.is_empty f.type_params && List.is_empty f.class_type_params)

(* Registers the class, and returns its declaration without the method
   templates. *)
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
  let check_initializer (v : variable) =
    if ctx.version < 1200 && Option.is_some v.initval && not v.is_const then
      compile_error "member initializers require AIN version 12 or later"
        (ASTVariable v)
  in
  let register_variable (v : variable) =
    check_initializer v;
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
          if ctx.version < 1200 && not (List.is_empty f.params) then
            compile_error
              "constructors with parameters require AIN version 12 or later"
              (ASTDeclaration (Function f));
          register_method f
      | Destructor f ->
          if not (String.equal f.name ("~" ^ unqualified_name)) then
            compile_error "destructor name doesn't match struct name"
              (ASTDeclaration (Function f));
          register_method f
      | Method f when not (List.is_empty f.type_params) ->
          f.class_name <- Some s.name;
          f.class_index <- Some index;
          f.is_private <- !in_private;
          add_member jaf_s f.name
            (MemberMethodTemplate (template_key f))
            (ASTStructDecl decl);
          register_function_template ctx f
      | Method f when f.is_static ->
          add_member jaf_s f.name MemberStaticMethod (ASTStructDecl decl);
          register_method f
      | Method f ->
          add_member jaf_s f.name MemberMethod (ASTStructDecl decl);
          register_method f
      | MemberDecl ds -> List.iter ds.vars ~f:register_variable
      | Property p ->
          check_property ctx ~in_interface:false p;
          Option.iter p.backing_field ~f:check_initializer;
          p.is_private <- !in_private;
          add_member jaf_s p.name (MemberProperty p) (ASTStructDecl decl);
          List.iter p.accessors ~f:(fun a -> register_method a.func));
  {
    s with
    decls =
      List.filter s.decls ~f:(function
        | Method f -> List.is_empty f.type_params
        | _ -> true);
  }

(* The methods of an interface have no definition. The accessors of its
   properties and events are methods. *)
let register_interface ctx (i : interfacedecl) =
  let node = ASTDeclaration (InterfaceDef i) in
  check_type_name ctx i.name node;
  let index = number_of_name ctx.struct_numbers i.name in
  let jaf_i = new_jaf_struct ~is_interface:true i.name i.loc index in
  Hashtbl.add_exn ctx.structs ~key:i.name ~data:jaf_i;
  let methods = Queue.create () in
  let register_method (f : fundecl) =
    f.class_name <- Some i.name;
    f.class_index <- Some index;
    register_function ctx f;
    Option.iter (function_entry_of ctx f) ~f:(fun e ->
        if not (Queue.mem methods e ~equal:phys_equal) then
          Queue.enqueue methods e)
  in
  List.iter i.decls ~f:(fun decl ->
      match decl with
      | Method f when not (List.is_empty f.type_params) ->
          compile_error "method template in an interface" (ASTStructDecl decl)
      | Method f ->
          add_member jaf_i f.name MemberMethod (ASTStructDecl decl);
          register_method f
      | Property p ->
          check_property ctx ~in_interface:true p;
          add_member jaf_i p.name (MemberProperty p) (ASTStructDecl decl);
          List.iter p.accessors ~f:(fun a -> register_method a.func)
      | AccessSpecifier _ | MemberDecl _ | Constructor _ | Destructor _ ->
          compiler_bug "unexpected declaration in an interface"
            (Some (ASTStructDecl decl)));
  jaf_i.vtable <- Queue.to_list methods

(* The value of an enumerator is an integer constant with an optional sign.
   An enumerator without a value follows the previous one. *)
let enum_values (e : enumdecl) =
  let rec eval (e : expression) =
    match e.node with
    | ConstInt i -> i
    | Unary (UMinus, e) -> -eval e
    | Unary (UPlus, e) -> eval e
    | _ ->
        compile_error "enum value must be an integer constant" (ASTExpression e)
  in
  let names = Hash_set.create (module String) in
  List.folding_map e.values ~init:(-1) ~f:(fun prev (name, value) ->
      (match Hash_set.strict_add names name with
      | Ok () -> ()
      | Error _ ->
          compile_error
            ("duplicate enum value: " ^ name)
            (ASTDeclaration (Enum e)));
      let n = match value with Some e -> eval e | None -> prev + 1 in
      (n, (name, n)))

(* A declaration without a body that no source file has. [params] are the
   names and the types of the parameters. *)
let generated_declaration loc name return params =
  let type_spec ty = { ty; location = loc } in
  {
    name;
    loc;
    return = type_spec return;
    params =
      List.map params ~f:(fun (name, ty) ->
          {
            name;
            location = loc;
            array_dim = [];
            is_const = false;
            is_private = false;
            kind = Parameter;
            type_spec = type_spec ty;
            initval = None;
            index = None;
            save_name = None;
            is_cast_var = false;
          });
    body = None;
    is_label = false;
    is_lambda = false;
    is_static = false;
    type_params = [];
    class_type_params = [];
    is_private = false;
    index = None;
    class_name = None;
    class_index = None;
  }

(* The functions that the compiler generates for the enum type [t]. *)
let enum_functions name loc t =
  let make = generated_declaration loc in
  [
    make (name ^ "@String") String [ ("value", t) ];
    make (name ^ "::Parse") (Option t) [ ("value", String) ];
    make (name ^ "::Parse") (Option t) [ ("value", Int) ];
    make (name ^ "::GetList") (Array t) [];
    make (name ^ "::IsExist") Bool [ ("value", Int) ];
    make (name ^ "::Numof") Int [];
  ]

let register_enum ctx (e : enumdecl) =
  let node = ASTDeclaration (Enum e) in
  let name =
    match e.name with
    | Some name -> name
    | None -> compile_error "anonymous enum types not supported" node
  in
  if ctx.version < 1200 then
    compile_error "enum types require AIN version 12 or later" node;
  check_type_name ctx name node;
  let values = enum_values e in
  let index = number_of_name ctx.enum_numbers name in
  let functions = enum_functions name e.loc (EnumType (name, index)) in
  Hashtbl.add_exn ctx.enums ~key:name
    ~data:{ name; loc = e.loc; index; values; functions };
  List.iter functions ~f:(register_function ctx)

(* The class that declares the method that [f] defines outside of the class,
   and the name of the method. *)
let class_of_definition ctx (f : fundecl) =
  match Util.parse_qualified_name f.name with
  | None, _ -> None
  | Some qual, name ->
      Option.map (Hashtbl.find ctx.structs qual) ~f:(fun s -> (s, name))

(* Makes the definition [f] a method of the class [s]. *)
let set_class_of_definition (f : fundecl) (s : jaf_struct) name =
  f.name <- name;
  f.class_name <- Some s.name;
  f.class_index <- Some s.index

let not_declared_in_class (f : fundecl) (s : jaf_struct) =
  compile_error
    (f.name ^ " is not declared in class " ^ s.name)
    (ASTDeclaration (Function f))

(* A function with type parameters. A definition of a method template outside
   of its class defines a method template that the class declares. *)
let register_template_definition ctx (f : fundecl) =
  let node = ASTDeclaration (Function f) in
  if not (List.is_empty f.class_type_params) then (
    if not (List.is_empty f.type_params) then
      compile_error "method templates of class templates not yet supported" node;
    match Util.parse_qualified_name f.name with
    | Some class_name, _ ->
        Hashtbl.update ctx.templates.class_methods class_name ~f:(fun defs ->
            Option.value defs ~default:[] @ [ f ])
    | None, _ -> compiler_bug "unqualified method definition" (Some node))
  else
    match (f.class_name, class_of_definition ctx f) with
    | None, Some (s, name) ->
        set_class_of_definition f s name;
        if not (Hashtbl.mem ctx.templates.function_templates (template_key f))
        then not_declared_in_class f s;
        register_function_template ~can_overload:false ctx f
    | _ -> register_function_template ctx f

(* Registers the declaration. Returns [None] for a template, and the
   declaration without its templates for the others. *)
let register_declaration ctx decl =
  match decl with
  | Global ds ->
      List.iter ds.vars ~f:(register_global ctx decl);
      Some decl
  | GlobalGroup gg ->
      if ctx.version < 500 then
        compile_error "Global groups require AIN version 5 or later"
          (ASTDeclaration decl);
      List.iter gg.vardecls ~f:(fun ds ->
          List.iter ds.vars ~f:(register_global ctx (Global ds)));
      Some decl
  | Function f when is_template_function f ->
      register_template_definition ctx f;
      None
  | Function ({ class_name = Some class_name; _ } as f) ->
      (* A generated method. *)
      Option.iter (Hashtbl.find ctx.structs class_name) ~f:(fun s ->
          add_member s f.name MemberMethod (ASTDeclaration decl));
      register_function ctx f;
      Some decl
  | Function f ->
      (* A definition of a method outside of its class defines a method that
         the class declares. *)
      (match class_of_definition ctx f with
      | None -> register_function ctx f
      | Some (s, name) ->
          set_class_of_definition f s name;
          (match Hashtbl.find s.members name with
          | Some MemberStaticMethod -> f.is_static <- true
          | _ -> ());
          if not (Hashtbl.mem ctx.functions (mangled_name f)) then
            not_declared_in_class f s;
          register_function ~can_overload:false ctx f);
      Some decl
  | FuncTypeDef f ->
      check_type_name ctx f.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.functypes ~key:f.name ~data:f;
      f.index <- Some (number_of_name ctx.functype_numbers f.name);
      Some decl
  | DelegateDef f when is_template_function f ->
      check_type_name ctx f.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.templates.delegates ~key:f.name ~data:f;
      None
  | DelegateDef f ->
      check_type_name ctx f.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.delegates ~key:f.name ~data:f;
      f.index <- Some (number_of_name ctx.delegate_numbers f.name);
      Some decl
  | StructDef s when not (List.is_empty s.type_params) ->
      check_type_name ctx s.name (ASTDeclaration decl);
      Hashtbl.add_exn ctx.templates.classes ~key:s.name ~data:s;
      None
  | StructDef s -> Some (StructDef (register_struct ctx s))
  | InterfaceDef i ->
      register_interface ctx i;
      Some decl
  | Enum e ->
      register_enum ctx e;
      Some decl

(* Registers the declarations. Returns them without the templates, which stay
   in the template table of the context. *)
let register ctx decls = List.filter_map decls ~f:(register_declaration ctx)

(* Identifies a function among declarations that are not registered: the class
   that declares it, its name in the class, and, in AIN v11+, where the
   functions of a name are overloads, the types of its parameters as the source
   writes them. A method that is defined
   outside of its class has the key of its declaration in the class. The name
   of an accessor is "P::get" and so on.

   A template function is a function template, a method template, or a method
   of a class template. Its key has [is_template], and the types of its
   parameters name the type parameters by their positions. *)
type function_key = {
  class_name : string option;
  name : string;
  param_types : jaf_type list option;
  is_template : bool;
}

(* Returns the function that gives the functions of a declaration in [decls]
   with their keys, in the order of the declaration. The declarations must not
   be registered. *)
let function_keys ctx decls =
  let classes =
    Hash_set.of_list
      (module String)
      (List.filter_map decls ~f:(function
        | StructDef s -> Some s.name
        | InterfaceDef i -> Some i.name
        | _ -> None))
  in
  let key ?(type_params = []) class_name name (f : fundecl) =
    let positions =
      List.mapi type_params ~f:(fun i p ->
          (p, Unresolved (Printf.sprintf "<%d>" i)))
    in
    let param_types =
      if ctx.version >= 1100 then
        Some
          (List.map f.params ~f:(fun p ->
               Template.subst_type positions p.type_spec.ty))
      else None
    in
    let is_template = not (List.is_empty type_params) in
    ({ class_name; name; param_types; is_template }, f)
  in
  let members ~class_type_params class_name decls =
    let key (f : fundecl) =
      key ~type_params:(class_type_params @ f.type_params)
    in
    List.concat_map decls ~f:(function
      | Constructor f | Destructor f | Method f ->
          [ key f (Some class_name) f.name f ]
      | Property p ->
          List.map p.accessors ~f:(fun a ->
              key a.func (Some class_name) a.func.name a.func)
      | AccessSpecifier _ | MemberDecl _ -> [])
  in
  function
  | Function f -> (
      let type_params = f.class_type_params @ f.type_params in
      match Util.parse_qualified_name f.name with
      | Some c, name when Hash_set.mem classes c ->
          [ key ~type_params (Some c) name f ]
      | _ -> [ key ~type_params None f.name f ])
  | StructDef s -> members ~class_type_params:s.type_params s.name s.decls
  | InterfaceDef i -> members ~class_type_params:[] i.name i.decls
  | Global _ | GlobalGroup _ | FuncTypeDef _ | DelegateDef _ | Enum _ -> []

(* Unregistration removes what the registration of a declaration put in the
   tables. The numbers of types stay. The other declaration of a function stays
   in its entry. *)

let remove_if_same table name value =
  match Hashtbl.find table name with
  | Some v when phys_equal v value -> Hashtbl.remove table name
  | _ -> ()

let remove_function table name (f : fundecl) =
  Hashtbl.change table name ~f:(fun entries ->
      let remove = function Some d when phys_equal d f -> None | d -> d in
      let entries =
        List.filter (Option.value entries ~default:[]) ~f:(fun e ->
            e.decl <- remove e.decl;
            e.def <- remove e.def;
            Option.is_some e.decl || Option.is_some e.def)
      in
      if List.is_empty entries then None else Some entries)

(* Removes the instances that are made from the function template or the
   method template whose declaration or definition is [f]. *)
let remove_function_instances ctx (f : fundecl) =
  let made_from_f ((e : function_entry), _) =
    Option.exists e.decl ~f:(phys_equal f)
    || Option.exists e.def ~f:(phys_equal f)
  in
  Hashtbl.filter_map_inplace ctx.templates.function_instances
    ~f:(fun instances ->
      let removed, kept = List.partition_tf instances ~f:made_from_f in
      List.iter removed ~f:(fun (_, (i : fundecl)) ->
          remove_function ctx.functions (mangled_name i) i);
      if List.is_empty kept then None else Some kept)

let unregister_function ctx (f : fundecl) =
  if List.is_empty f.type_params then
    remove_function ctx.functions (mangled_name f) f
  else (
    remove_function_instances ctx f;
    remove_function ctx.templates.function_templates (template_key f) f)

let unregister_declaration ctx decl =
  let unregister_globals (ds : vardecls) =
    List.iter ds.vars ~f:(fun g -> remove_if_same ctx.globals g.name g)
  in
  match decl with
  | Global ds -> unregister_globals ds
  | GlobalGroup gg -> List.iter gg.vardecls ~f:unregister_globals
  | Function f when not (List.is_empty f.class_type_params) ->
      Option.iter
        (fst (Util.parse_qualified_name f.name))
        ~f:
          (Hashtbl.change ctx.templates.class_methods ~f:(fun defs ->
               match
                 List.filter (Option.value defs ~default:[]) ~f:(fun d ->
                     not (phys_equal d f))
               with
               | [] -> None
               | defs -> Some defs))
  | Function f -> unregister_function ctx f
  | FuncTypeDef f -> remove_if_same ctx.functypes f.name f
  | DelegateDef f when is_template_function f ->
      remove_if_same ctx.templates.delegates f.name f
  | DelegateDef f -> remove_if_same ctx.delegates f.name f
  | StructDef s when not (List.is_empty s.type_params) ->
      remove_if_same ctx.templates.classes s.name s
  | StructDef { name; loc; decls; _ } | InterfaceDef { name; loc; decls } ->
      (match Hashtbl.find ctx.structs name with
      | Some jaf_s when phys_equal jaf_s.loc loc ->
          Hashtbl.remove ctx.structs name
      | _ -> ());
      List.iter decls ~f:(function
        | Constructor f | Destructor f | Method f -> unregister_function ctx f
        | Property p ->
            List.iter p.accessors ~f:(fun a -> unregister_function ctx a.func)
        | AccessSpecifier _ | MemberDecl _ -> ())
  | Enum e -> (
      match Option.bind e.name ~f:(Hashtbl.find ctx.enums) with
      | Some jaf_e when phys_equal jaf_e.loc e.loc ->
          Hashtbl.remove ctx.enums jaf_e.name;
          List.iter jaf_e.functions ~f:(unregister_function ctx)
      | _ -> ())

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

(* DG_Func<A1, ..., An, R> is the delegate type R(A1, ..., An). [name] is the
   name of the instance. *)
let dg_func_instance name args loc =
  let params, return =
    match List.rev args with
    | return :: params -> (List.rev params, return)
    | [] -> CompileError.raise "DG_Func requires a type argument" loc
  in
  let param_name i =
    match params with [ _ ] -> "arg" | _ -> Printf.sprintf "arg%d" (i + 1)
  in
  generated_declaration loc name return
    (List.mapi params ~f:(fun i t -> (param_name i, t)))

(* The declarations of the instance of the class template or the delegate
   template [name] for the type arguments [args]. *)
let instance_declarations ctx name args loc =
  match
    ( Hashtbl.find ctx.templates.classes name,
      Hashtbl.find ctx.templates.delegates name )
  with
  | Some t, _ ->
      Template.instantiate_class t
        (Hashtbl.find_multi ctx.templates.class_methods name)
        args loc
  | None, Some t -> [ DelegateDef (Template.instantiate_delegate t args loc) ]
  | None, None when String.equal name "DG_Func" ->
      [
        DelegateDef
          (dg_func_instance (Template.instance_name name args) args loc);
      ]
  | None, None -> CompileError.raise ("Undefined template: " ^ name) loc

(*
 * AST pass to resolve user-defined types (struct/enum/function types).
 * [resolve] resolves the declarations of a template instance.
 *)
class type_resolve_visitor ctx ~(resolve : declaration list -> unit) =
  object (self)
    inherit ivisitor as super

    method resolve_type name node =
      match Hashtbl.find ctx.structs name with
      | Some s when s.is_interface -> IFace (name, s.index)
      | Some s -> Struct (name, s.index)
      | None -> (
          match Hashtbl.find ctx.functypes name with
          | Some ft -> FuncType (Some (name, Option.value_exn ft.index))
          | None -> (
              match Hashtbl.find ctx.delegates name with
              | Some dg -> Delegate (Some (name, Option.value_exn dg.index))
              | None -> (
                  match Hashtbl.find ctx.enums name with
                  | Some e -> EnumType (name, e.index)
                  | None -> (
                      match name with
                      | "IMainSystem" -> IMainSystem
                      | _ -> compile_error ("Undefined type: " ^ name) node))))

    (* The name of the instance of the template [name] for the type arguments
       [args]. The instance is made, registered, and resolved at its first
       use. *)
    method instance name args (ts : type_specifier) =
      let instance = Template.instance_name name args in
      if
        not
          (Hashtbl.mem ctx.structs instance
          || Hashtbl.mem ctx.delegates instance)
      then (
        let decls = instance_declarations ctx name args ts.location in
        Hashtbl.set ctx.templates.type_instances ~key:instance
          ~data:{ template = name; args; decls };
        let decls = register ctx decls in
        resolve decls;
        Queue.enqueue ctx.templates.pending decls);
      instance

    (* The type of an interface value is "ref I". The name of an interface
       stands alone where [name_only] is true, and as the element of
       varref<T>. *)
    method private resolve_type_specifier ~name_only ts =
      let rec resolve ~name_only t =
        match t with
        | Unresolved name -> (
            match self#resolve_type name (ASTType ts) with
            | IFace _ when not name_only ->
                compile_error
                  (Printf.sprintf
                     "The type of an interface reference is ref %s." name)
                  (ASTType ts)
            | t -> t)
        | UnresolvedGeneric (name, args) ->
            self#resolve_type (self#instance name args ts) (ASTType ts)
        | Ref t -> (
            match resolve ~name_only:true t with
            | IFace _ as t -> t
            | t -> Ref t)
        | Array t -> Array (resolve ~name_only:false t)
        | VarRef t -> VarRef (resolve ~name_only:true t)
        | _ -> t
      in
      ts.ty <- resolve ~name_only ts.ty

    method! visit_type_specifier ts =
      self#resolve_type_specifier ~name_only:false ts

    (* The implements list names interfaces. *)
    method! visit_declaration d =
      (match d with
      | StructDef s ->
          List.iter s.interfaces
            ~f:(self#resolve_type_specifier ~name_only:true)
      | _ -> ());
      super#visit_declaration d

    (* "var x = T(e)" and "e is T x" name the class or the interface T. *)
    method! visit_vardecls ds =
      if List.exists ds.vars ~f:(fun v -> v.is_cast_var) then
        self#resolve_type_specifier ~name_only:true ds.typespec;
      super#visit_vardecls ds

    method! visit_variable v =
      if v.is_cast_var then
        self#resolve_type_specifier ~name_only:true v.type_spec;
      super#visit_variable v

    (* The type arguments of a function template or a method template stay
       as the source writes them. Type analysis makes the instance from
       them. *)
    method! visit_expression e =
      match e.node with
      | Generic (e, _) -> self#visit_expression e
      | AsCast (e, ts) ->
          self#visit_expression e;
          self#resolve_type_specifier ~name_only:true ts
      | _ -> super#visit_expression e

    (* A lambda belongs to the class of the enclosing function. A lambda in
       the initializer of a member belongs to the class of the member. *)
    method! visit_fundecl decl =
      (if decl.is_lambda then
         match self#env#current_function with
         | Some parent ->
             decl.class_name <- parent.class_name;
             decl.class_index <- parent.class_index;
             decl.is_static <- parent.is_static
         | None ->
             Option.iter
               (Option.bind self#current_struct_name
                  ~f:(Hashtbl.find ctx.structs))
               ~f:(fun s ->
                 decl.class_name <- Some s.name;
                 decl.class_index <- Some s.index));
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
  end

(* Resolves the type specifiers in [decls]. All types that [decls] refer to
   must be registered. *)
let rec resolve ctx decls =
  (new type_resolve_visitor ctx ~resolve:(resolve ctx))#visit_toplevel decls

let resolve_expression ctx expr =
  (new type_resolve_visitor ctx ~resolve:(resolve ctx))#visit_expression expr

(* Makes the instance of the class template or the delegate template [name]
   for the type arguments [args], as the source writes them, if it is not made
   yet. *)
let instantiate_type ctx name args location =
  ignore
    ((new type_resolve_visitor ctx ~resolve:(resolve ctx))#instance name args
       { ty = Untyped; location }
      : string)

(* The class templates and the delegate templates that [decls] declare, and
   the class templates whose methods [decls] define. *)
let type_templates decls =
  List.filter_map decls ~f:(function
    | StructDef s when not (List.is_empty s.type_params) -> Some s.name
    | DelegateDef f when is_template_function f -> Some f.name
    | Function f when not (List.is_empty f.class_type_params) ->
        fst (Util.parse_qualified_name f.name)
    | _ -> None)

(* Makes the instances of the templates [names] again from the templates in
   the template table, and puts their declarations in the queue of the
   instances. Returns the errors. An instance whose template is not in the
   table, or that has errors, has no declarations in the context; a type that
   refers to it makes it again. *)
let remake_instances ctx names =
  let remake i =
    let template_loc =
      match
        ( Hashtbl.find ctx.templates.classes i.template,
          Hashtbl.find ctx.templates.delegates i.template )
      with
      | Some t, _ -> Some t.loc
      | None, Some t -> Some t.loc
      | None, None -> None
    in
    Option.iter template_loc ~f:(fun loc ->
        i.decls <- instance_declarations ctx i.template i.args loc;
        let decls = register ctx i.decls in
        resolve ctx decls;
        Queue.enqueue ctx.templates.pending decls)
  in
  (* Resolving an instance can add instances to the table. *)
  Hashtbl.data ctx.templates.type_instances
  |> List.filter ~f:(fun i -> List.mem names i.template ~equal:String.equal)
  |> List.filter_map ~f:(fun i ->
      unregister ctx i.decls;
      i.decls <- [];
      try
        remake i;
        None
      with Compile_error e ->
        unregister ctx i.decls;
        i.decls <- [];
        Some e)

(* The function templates or the method templates of [key] in the template
   table that take [n] type arguments. *)
let function_templates ctx key n =
  List.filter (Hashtbl.find_multi ctx.templates.function_templates key)
    ~f:(fun e -> List.length (entry_fundecl e).type_params = n)

(* The declaration of the instance of the template [entry] for the type
   arguments [args], without its body. Its types are resolved, and it is not
   registered. Overload resolution among templates compares these
   signatures. *)
let function_instance_signature ctx (entry : function_entry) args loc =
  let f =
    Template.instantiate_function
      { (entry_fundecl entry) with body = None }
      args loc
  in
  resolve ctx [ Function f ];
  f

(* The instance of the template [entry] for the type arguments [args], as the
   source writes them. The instance is made, registered, and resolved at its
   first use, and its declaration is put in the queue of the instances. *)
let function_instance ctx (entry : function_entry) args loc =
  let t = entry_fundecl entry in
  let name =
    mangled_name { t with name = Template.instance_name t.name args }
  in
  match
    List.find (Hashtbl.find_multi ctx.templates.function_instances name)
      ~f:(fun (e, _) -> phys_equal e entry)
  with
  | Some (_, f) -> f
  | None ->
      if Option.is_none t.body then
        CompileError.raise ("No definition of " ^ template_key t ^ " found") loc;
      let f = Template.instantiate_function t args loc in
      register_function ctx f;
      resolve ctx [ Function f ];
      Hashtbl.add_multi ctx.templates.function_instances ~key:name
        ~data:(entry, f);
      Queue.enqueue ctx.templates.pending [ Function f ];
      f

(* Takes the template instances that are made since the last call. Each
   element is the declarations of an instance. An instance of a class template
   or a delegate template follows the instances that its declarations make. *)
let take_instances ctx =
  let instances = Queue.to_list ctx.templates.pending in
  Queue.clear ctx.templates.pending;
  instances

let resolve_hll ctx decls =
  (new hll_type_resolve_visitor)#visit_toplevel decls;
  resolve ctx decls

(* True if the class has constructors and all of them have parameters. An
   object of such a class is not made without arguments. *)
let needs_constructor_arguments ctx class_name =
  let constructors = find_functions ctx (class_name ^ "@0") in
  (not (List.is_empty constructors))
  && List.for_all constructors ~f:(fun f -> not (List.is_empty f.params))

(* The object that a variable of a class gets without an initializer is made
   by the constructor without parameters. *)
let check_default_constructor ctx (v : variable) =
  match (v.type_spec.ty, v.initval) with
  | Struct (name, _), None ->
      if needs_constructor_arguments ctx name then
        compile_error
          (name ^ " has no constructor without parameters")
          (ASTVariable v)
  | _ -> ()

(* Finds the methods of the class that implement its interfaces, and makes
   its vtable. *)
let define_interfaces ctx (s : structdecl) =
  let jaf_s = Hashtbl.find_exn ctx.structs s.name in
  let node = ASTDeclaration (StructDef s) in
  let implementation (i : jaf_struct) (m : function_entry) =
    let m = entry_fundecl m in
    let candidates =
      Hashtbl.find_multi ctx.functions (method_mangled_name s.name m.name)
    in
    match
      List.find candidates ~f:(fun e ->
          ft_compatible (ft_of_fundecl m) (ft_of_fundecl (entry_fundecl e)))
    with
    | Some e -> e
    | None ->
        compile_error
          (Printf.sprintf "%s does not implement %s::%s" s.name i.name m.name)
          node
  in
  let interfaces, vtable =
    List.fold s.interfaces ~init:([], []) ~f:(fun (interfaces, vtable) ts ->
        match ts.ty with
        | IFace (name, _) ->
            let i = Hashtbl.find_exn ctx.structs name in
            ( (i, List.length vtable) :: interfaces,
              vtable @ List.map i.vtable ~f:(implementation i) )
        | t ->
            compile_error
              (jaf_type_to_string t ^ " is not an interface")
              (ASTType ts))
  in
  jaf_s.interfaces <- List.rev interfaces;
  jaf_s.vtable <- vtable

(* Checks the rules that need the resolved types of all declarations, and
   makes the vtables of the classes. *)
let define_classes ctx decls =
  List.iter decls ~f:(function
    | Global ds -> List.iter ds.vars ~f:(check_default_constructor ctx)
    | GlobalGroup gg ->
        List.iter gg.vardecls ~f:(fun ds ->
            List.iter ds.vars ~f:(check_default_constructor ctx))
    | StructDef s ->
        define_interfaces ctx s;
        List.iter s.decls ~f:(function
          | MemberDecl ds ->
              List.iter ds.vars ~f:(check_default_constructor ctx)
          | Property { backing_field = Some v; _ } ->
              check_default_constructor ctx v
          | _ -> ())
    | Function _ | FuncTypeDef _ | DelegateDef _ | InterfaceDef _ | Enum _ -> ())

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

(* In AIN v11+, the functions of a library with the same name are overloads.
   Two of them can have the same signature: each declaration is an entry of
   the library, and the entries are numbered in order. *)
let check_library ctx import_name (functions : fundecl list) =
  (if ctx.version < 1100 then
     match
       List.find_a_dup functions ~compare:(fun a b ->
           String.compare a.name b.name)
     with
     | Some f ->
         compile_error
           ("Duplicate HLL function: " ^ f.name)
           (ASTDeclaration (Function f))
     | None -> ());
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
