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

open Common
open Base
open Jaf
open CompileError

(* A patch does not change the existing bytecode or table entries of the base
   AIN. It appends new code to the end of the CODE section, and appends new
   entries to the end of each table. A replaced function keeps its FUNC index,
   and only its address, variables, and CRC change. Thus the existing
   CALLFUNC and CALLMETHOD instructions, function pointer values, and struct
   constructors and destructors call the new body.

   The appended code has no EOF instruction and no FNAM entry. sys4dc
   (CodeSection.remove_overridden_functions) uses the last code of each
   function, and decompiles the code after the last EOF to remaining.jaf.

   The base AIN gives the indices and types of the existing entries. The project
   and the --source files give the declarations that the selected code uses.
   Declarations are bound to the base AIN entries by name, and in AIN v11+,
   where the functions of a name are overloads, functions also by the types of
   their parameters. Selection happens before registration, and identifies a
   function by its key (Declarations.function_key). The bodies that are not
   selected are removed before registration, so the usual passes run on all
   declarations but check and compile only the selected bodies. An
   auto-implemented accessor gets its body only if it is selected.

   Templates keep their bodies, because an instance that the base AIN does not
   have is added with all its functions. Selecting a template selects its
   instances in the base AIN. The patch makes them, and an instance that the
   base AIN has keeps only the bodies that are selected. *)

type source = {
  path : string;
  debug_path : string;
  origin : [ `Project | `Project_selected | `Extra ];
  kind : [ `Jaf | `Hll of string ];
}

let sprintf = Printf.sprintf

(* [src_no] is the index of [src] in the source list, and [ord] is the position
   of [decl] in that source. *)
type entry = { decl : declaration; src : source; src_no : int; ord : int }

let is_selected_source src =
  match src.origin with `Extra | `Project_selected -> true | `Project -> false

(* A function of the declarations before registration. A function is [defined]
   if it has a body in the source, or is an auto-implemented accessor. *)
type func = {
  entry : entry;
  key : Declarations.function_key;
  fd : fundecl;
  defined : bool;
}

let display_name (key : Declarations.function_key) =
  match key.class_name with Some c -> c ^ "::" ^ key.name | None -> key.name

let auto_accessors decl =
  match decl with
  | StructDef s ->
      List.concat_map s.decls ~f:(function
        | Property p ->
            List.filter_map p.accessors ~f:(fun a ->
                if a.is_auto then Some a.func else None)
        | _ -> [])
  | _ -> []

(* The functions of [entries]. [keys] is from [Declarations.function_keys]. *)
let functions_of keys entries =
  List.concat_map entries ~f:(fun e ->
      let autos = auto_accessors e.decl in
      List.map (keys e.decl) ~f:(fun (key, fd) ->
          {
            entry = e;
            key;
            fd;
            defined =
              Option.is_some fd.body || List.mem autos fd ~equal:phys_equal;
          }))

(* Calls [f] for each accessor of the class [decl], with the class name, the
   property, and the key of the accessor. *)
let iter_accessors keys decl ~f =
  match decl with
  | StructDef s ->
      let keys = keys decl in
      List.iter s.decls ~f:(function
        | Property p ->
            List.iter p.accessors ~f:(fun a ->
                List.iter keys ~f:(fun (key, fd) ->
                    if phys_equal fd a.func then f s.name p a key))
        | _ -> ())
  | _ -> ()

(* A method definition outside of its class that is not a template. *)
let is_method_definition keys decl =
  match (decl, keys decl) with
  | ( Function _,
      [ ({ Declarations.class_name = Some _; is_template = false; _ }, _) ] ) ->
      true
  | _ -> false

let global_vars_with_group decl =
  match decl with
  | Global ds -> List.map ds.vars ~f:(fun v -> (v, None))
  | GlobalGroup gg ->
      List.concat_map gg.vardecls ~f:(fun ds ->
          List.map ds.vars ~f:(fun v -> (v, Some gg.name)))
  | _ -> []

let is_class_template (s : structdecl) = not (List.is_empty s.type_params)

(* Replaces each declaration in [project] with the declaration of the same kind
   and name in [extras], and returns [project] followed by the remaining
   [extras]. Functions match by key, and globals match by variable. A template
   replaces only a template. Declarations in [extras] do not replace other
   declarations in [extras]. *)
let replace_declarations keys project extras =
  (* Collect the declarations in [extras] by kind and name. *)
  let ext_structs = Hashtbl.create (module String) in
  let ext_funcs = Hash_set.Poly.create () in
  let ext_functypes = Hash_set.create (module String) in
  let ext_delegates = Hashtbl.create (module String) in
  let ext_interfaces = Hash_set.create (module String) in
  let ext_enums = Hash_set.create (module String) in
  let ext_globals = Hashtbl.create (module String) in
  List.iter extras ~f:(fun e ->
      match e.decl with
      | StructDef s -> (
          match Hashtbl.add ext_structs ~key:s.name ~data:(s, e) with
          | `Duplicate ->
              compile_error
                (s.name ^ " is already declared")
                (ASTDeclaration e.decl)
          | `Ok -> ())
      | Function _ ->
          List.iter (keys e.decl) ~f:(fun (key, _) ->
              Hash_set.add ext_funcs key)
      | FuncTypeDef fd -> Hash_set.add ext_functypes fd.name
      | DelegateDef fd -> Hashtbl.set ext_delegates ~key:fd.name ~data:(fd, e)
      | InterfaceDef i -> Hash_set.add ext_interfaces i.name
      | Enum { name = Some name; _ } -> Hash_set.add ext_enums name
      | Global _ | GlobalGroup _ ->
          List.iter (global_vars_with_group e.decl) ~f:(fun (v, group) ->
              match Hashtbl.add ext_globals ~key:v.name ~data:(v, group) with
              | `Duplicate ->
                  compile_error "duplicate global definition" (ASTVariable v)
              | `Ok -> ())
      | Enum { name = None; _ } -> ());
  let check_same_kind name ~is_template ~ext_is_template (ext : entry) =
    if not (Bool.equal is_template ext_is_template) then
      compile_error (name ^ " is already declared") (ASTDeclaration ext.decl)
  in
  (* Remove the project declarations that [extras] replace. Replacement structs
     and globals go to the position of the project declaration, because
     out-of-class method definitions must come after their class, and global
     indices follow the declaration order. *)
  let project_struct_names = Hash_set.create (module String) in
  let moved_globals = Hash_set.create (module String) in
  let replace_vars group (ds : vardecls) =
    let vars =
      List.map ds.vars ~f:(fun v ->
          match Hashtbl.find ext_globals v.name with
          | None -> v
          | Some (ext_v, ext_group) ->
              if not (Option.equal String.equal group ext_group) then
                compile_error
                  (sprintf
                     "Global %s must be declared in the same group as in the \
                      project"
                     v.name)
                  (ASTVariable ext_v);
              Hash_set.add moved_globals v.name;
              ext_v)
    in
    { ds with vars }
  in
  let project =
    List.filter_map project ~f:(fun e ->
        match e.decl with
        | StructDef s -> (
            Hash_set.add project_struct_names s.name;
            match Hashtbl.find ext_structs s.name with
            | Some (ext_s, ext) ->
                check_same_kind s.name ~is_template:(is_class_template s)
                  ~ext_is_template:(is_class_template ext_s) ext;
                Some ext
            | None -> Some e)
        | Function _ ->
            if
              List.exists (keys e.decl) ~f:(fun (key, _) ->
                  Hash_set.mem ext_funcs key)
            then None
            else Some e
        | FuncTypeDef fd ->
            if Hash_set.mem ext_functypes fd.name then None else Some e
        | DelegateDef fd -> (
            match Hashtbl.find ext_delegates fd.name with
            | Some (ext_fd, ext) ->
                check_same_kind fd.name
                  ~is_template:(Declarations.is_template_function fd)
                  ~ext_is_template:(Declarations.is_template_function ext_fd)
                  ext;
                None
            | None -> Some e)
        | InterfaceDef i ->
            if Hash_set.mem ext_interfaces i.name then None else Some e
        | Enum { name = Some name; _ } ->
            if Hash_set.mem ext_enums name then None else Some e
        | Global ds -> Some { e with decl = Global (replace_vars None ds) }
        | GlobalGroup gg ->
            Some
              {
                e with
                decl =
                  GlobalGroup
                    {
                      gg with
                      vardecls =
                        List.map gg.vardecls ~f:(replace_vars (Some gg.name));
                    };
              }
        | Enum { name = None; _ } -> Some e)
  in
  (* Remove the structs and globals that moved into [project]. *)
  let remove_moved_vars (ds : vardecls) =
    {
      ds with
      vars =
        List.filter ds.vars ~f:(fun v ->
            not (Hash_set.mem moved_globals v.name));
    }
  in
  let extras =
    List.filter_map extras ~f:(fun e ->
        match e.decl with
        | StructDef s when Hash_set.mem project_struct_names s.name -> None
        | Global ds -> Some { e with decl = Global (remove_moved_vars ds) }
        | GlobalGroup gg ->
            Some
              {
                e with
                decl =
                  GlobalGroup
                    {
                      gg with
                      vardecls = List.map gg.vardecls ~f:remove_moved_vars;
                    };
              }
        | _ -> Some e)
  in
  project @ extras

(* A template whose instances a target selects: a class template, or a
   function template or method template by its class and name. *)
type template =
  | Class_template of string
  | Function_template of string option * string

(* The declarations that the patch compiles or adds. [functions] maps the keys
   of functions that are not templates to the declarations whose bodies are
   compiled. [templates] has the classes and the names of the template
   functions that are selected. [template_targets] has the targets that select
   only templates, which must have instances in the base AIN. *)
type selection = {
  functions : (Declarations.function_key, fundecl * source) Hashtbl.t;
  templates : (string option * string) Hash_set.t;
  mutable template_targets : (string * template list) list;
  structs : string Hash_set.t;
  functypes : string Hash_set.t;
  delegates : string Hash_set.t;
  interfaces : string Hash_set.t;
  enums : string Hash_set.t;
  rebuild_globals : bool;
}

let is_selected (sel : selection) key (fd : fundecl) =
  Option.exists (Hashtbl.find sel.functions key) ~f:(fun (selected, _) ->
      phys_equal selected fd)

let declares_globals decl =
  match decl with
  | GlobalGroup _ -> true
  | Global ds -> List.exists ds.vars ~f:(fun v -> not v.is_const)
  | _ -> false

let defined_twice key (a : source) (b : source) =
  raise_message
    (sprintf "Function %s is defined in both %s and %s" (display_name key)
       a.path b.path)

let select_from_sources (sel : selection) funcs entries =
  List.iter funcs ~f:(fun f ->
      if is_selected_source f.entry.src && f.defined then
        if f.key.is_template then
          Hash_set.add sel.templates (f.key.class_name, f.key.name)
        else
          match Hashtbl.find sel.functions f.key with
          | Some (_, prev_src) -> defined_twice f.key prev_src f.entry.src
          | None ->
              Hashtbl.set sel.functions ~key:f.key ~data:(f.fd, f.entry.src));
  List.iter entries ~f:(fun e ->
      if is_selected_source e.src then
        match e.decl with
        | StructDef s -> Hash_set.add sel.structs s.name
        | FuncTypeDef fd -> Hash_set.add sel.functypes fd.name
        | DelegateDef fd -> Hash_set.add sel.delegates fd.name
        | InterfaceDef i -> Hash_set.add sel.interfaces i.name
        | Enum { name = Some name; _ } -> Hash_set.add sel.enums name
        | _ -> ())

(* The names of all declarations, used to resolve target names. A
   [definitions] value is [None] if no declaration of the function is defined.
   [functions] maps a class and a name to the keys of the overloads, and
   [properties] maps a class and the name of a property or an event to the
   keys of its accessors. *)
type name_index = {
  definitions :
    (Declarations.function_key, (fundecl * source) option) Hashtbl.t;
  functions :
    (string option * string, Declarations.function_key list) Hashtbl.t;
  properties : (string * string, Declarations.function_key list) Hashtbl.t;
  struct_decls : (string, structdecl) Hashtbl.t;
  functype_names : string Hash_set.t;
  delegate_names : string Hash_set.t;
  interface_names : string Hash_set.t;
  enum_names : string Hash_set.t;
  global_names : string Hash_set.t;
  class_consts : string Hash_set.t;
}

let build_name_index (sel : selection) keys funcs entries =
  let idx =
    {
      definitions = Hashtbl.Poly.create ();
      functions = Hashtbl.Poly.create ();
      properties = Hashtbl.Poly.create ();
      struct_decls = Hashtbl.create (module String);
      functype_names = Hash_set.create (module String);
      delegate_names = Hash_set.create (module String);
      interface_names = Hash_set.create (module String);
      enum_names = Hash_set.create (module String);
      global_names = Hash_set.create (module String);
      class_consts = Hash_set.create (module String);
    }
  in
  (* A function can have only one body, but a body in a selected source
     overrides the other bodies. *)
  List.iter funcs ~f:(fun f ->
      if not (Hashtbl.mem idx.definitions f.key) then
        Hashtbl.add_multi idx.functions
          ~key:(f.key.class_name, f.key.name)
          ~data:f.key;
      Hashtbl.update idx.definitions f.key ~f:(fun prev ->
          match (Option.join prev, f.defined) with
          | Some (_, src), true when not (Hashtbl.mem sel.functions f.key) ->
              defined_twice f.key src f.entry.src
          | None, true -> Some (f.fd, f.entry.src)
          | def, _ -> def));
  List.iter entries ~f:(fun e ->
      iter_accessors keys e.decl ~f:(fun class_name p _ key ->
          Hashtbl.add_multi idx.properties ~key:(class_name, p.name) ~data:key));
  List.iter entries ~f:(fun e ->
      match e.decl with
      | StructDef s ->
          Hashtbl.set idx.struct_decls ~key:s.name ~data:s;
          List.iter s.decls ~f:(function
            | MemberDecl ds when ds.is_const_decls ->
                List.iter ds.vars ~f:(fun v ->
                    Hash_set.add idx.class_consts (s.name ^ "::" ^ v.name))
            | _ -> ())
      | FuncTypeDef fd -> Hash_set.add idx.functype_names fd.name
      | DelegateDef fd -> Hash_set.add idx.delegate_names fd.name
      | InterfaceDef i -> Hash_set.add idx.interface_names i.name
      | Enum { name = Some name; _ } -> Hash_set.add idx.enum_names name
      | GlobalGroup gg -> Hash_set.add idx.global_names gg.name
      | Global _ | Enum { name = None; _ } | Function _ -> ());
  List.iter entries ~f:(fun e ->
      List.iter (global_vars_with_group e.decl) ~f:(fun (v, _) ->
          Hash_set.add idx.global_names v.name));
  idx

(* Splits the target "C::M" into the name of a class and the name of a member.
   A class name can contain "::", and so can the name of an accessor, as in
   "C::P::get". The longest class name is used. *)
let split_target idx target =
  let rec find pos found =
    match String.substr_index target ~pattern:"::" ~pos with
    | None -> found
    | Some i ->
        let qual = String.prefix target i in
        let found =
          if Hashtbl.mem idx.struct_decls qual then
            Some (qual, String.drop_prefix target (i + 2))
          else found
        in
        find (i + 2) found
  in
  find 0 None

let select_target (sel : selection) idx target =
  let template_of_key (key : Declarations.function_key) =
    match key.class_name with
    | Some c
      when Option.exists (Hashtbl.find idx.struct_decls c) ~f:is_class_template
      ->
        Class_template c
    | c -> Function_template (c, key.name)
  in
  (* Selects the functions of [keys] that are defined. *)
  let select keys =
    let result =
      List.fold keys ~init:`No_definition ~f:(fun result key ->
          if Hashtbl.mem sel.functions key then `Selected
          else
            match Hashtbl.find idx.definitions key with
            | Some (Some (fd, src)) ->
                if key.is_template then
                  Hash_set.add sel.templates (key.class_name, key.name)
                else Hashtbl.set sel.functions ~key ~data:(fd, src);
                `Selected
            | _ -> result)
    in
    if List.for_all keys ~f:(fun key -> key.is_template) then
      sel.template_targets <-
        ( target,
          List.dedup_and_sort ~compare:Poly.compare
            (List.map keys ~f:template_of_key) )
        :: sel.template_targets;
    result
  in
  let no_definition () =
    raise_message (sprintf "No definition of %s found" target)
  in
  let unknown () =
    if Hash_set.mem idx.global_names target then
      raise_message
        (sprintf "Globals cannot be selected by name; use --globals: %s" target)
    else if Hash_set.mem idx.class_consts target then
      raise_message (sprintf "Constants cannot be patch targets: %s" target)
    else raise_message (sprintf "Unknown patch target: %s" target)
  in
  match split_target idx target with
  | Some (qual, name) -> (
      (* A property or event name selects its accessors. *)
      match
        ( Hashtbl.find idx.functions (Some qual, name),
          Hashtbl.find idx.properties (qual, name) )
      with
      | Some keys, _ | None, Some keys -> (
          match select keys with
          | `Selected -> ()
          | `No_definition -> no_definition ())
      | None, None -> unknown ())
  | None -> (
      let func =
        Option.map (Hashtbl.find idx.functions (None, target)) ~f:select
      in
      let struct_decl = Hashtbl.find idx.struct_decls target in
      if Option.exists struct_decl ~f:is_class_template then
        sel.template_targets <-
          (target, [ Class_template target ]) :: sel.template_targets;
      let others =
        List.filter_map
          [
            (Option.is_some struct_decl, sel.structs);
            (Hash_set.mem idx.functype_names target, sel.functypes);
            (Hash_set.mem idx.delegate_names target, sel.delegates);
            (Hash_set.mem idx.interface_names target, sel.interfaces);
            (Hash_set.mem idx.enum_names target, sel.enums);
          ]
          ~f:(fun (found, set) -> if found then Some set else None)
      in
      List.iter others ~f:(fun set -> Hash_set.add set target);
      match func with
      | Some `Selected -> ()
      | Some `No_definition when List.is_empty others -> no_definition ()
      | None when List.is_empty others -> unknown ()
      | Some `No_definition | None -> ())

(* Removes the bodies that are not selected. Templates keep their bodies.
   Returns the entries without the out-of-class method definitions that have no
   body: such a definition only repeats the in-class declaration, and causes an
   error if a replacement class does not declare the method. *)
let strip_bodies (sel : selection) keys funcs entries =
  List.iter funcs ~f:(fun f ->
      if
        Option.is_some f.fd.body && (not f.key.is_template)
        && not (is_selected sel f.key f.fd)
      then f.fd.body <- None);
  List.filter entries ~f:(fun e ->
      match e.decl with
      | Function fd ->
          Option.is_some fd.body || not (is_method_definition keys e.decl)
      | _ -> true)

(* The selected auto-implemented accessors of classes that are not templates,
   with their properties. *)
let selected_auto_accessors (sel : selection) keys entries =
  List.concat_map entries ~f:(fun e ->
      let accessors = ref [] in
      iter_accessors keys e.decl ~f:(fun _ p a key ->
          if a.is_auto && is_selected sel key a.func then
            accessors := (p, a) :: !accessors);
      List.rev !accessors)

class jump_check_visitor =
  object
    inherit ivisitor as super

    method! visit_statement stmt =
      (match stmt.node with
      | Jump _ | Jumps _ ->
          compile_error "Scenario labels cannot be patched in AIN version 1"
            (ASTStatement stmt)
      | _ -> ());
      super#visit_statement stmt
  end

(* In AIN version 1, scenario labels are in SLBL instead of FUNC, and jump uses
   the SLBL address. Appended code cannot change these addresses. *)
let check_v1_restrictions (sel : selection) =
  Hashtbl.iter sel.functions ~f:(fun (fd, _) ->
      if fd.is_label then
        compile_error "Scenario labels cannot be patched in AIN version 1"
          (ASTDeclaration (Function fd));
      (new jump_check_visitor)#visit_fundecl fd)

(* In AIN v12, the names of the base AIN entries have the qualifier readonly in
   their type arguments, which the names in the source do not have. *)
let without_readonly name =
  String.substr_replace_all name ~pattern:"readonly " ~with_:""

(* The base AIN before the patch. An index below the size of a table refers to
   an existing entry, and other indices refer to entries that the patch adds.
   The names are without the qualifier readonly. [functions] maps a name to the
   indices of the functions of the name, in ascending order. The entries of a
   type with the same name have the canonical index of the first of them. *)
type base_info = {
  sizes : Layout.table_sizes;
  functions : (string, int list) Hashtbl.t;
  struct_names : string array;
  delegate_names : string array;
  canonical_structs : int array;
  canonical_delegates : int array;
}

let canonical_indices names =
  let first = Hashtbl.create (module String) in
  Array.mapi names ~f:(fun i name ->
      Hashtbl.find_or_add first name ~default:(fun () -> i))

let base_info ain =
  let sizes = Layout.table_sizes ain in
  let functions = Hashtbl.create (module String) in
  for i = sizes.nr_functions - 1 downto 0 do
    Hashtbl.add_multi functions
      ~key:(without_readonly (Ain.get_function_by_index ain i).name)
      ~data:i
  done;
  let struct_names =
    Array.init sizes.nr_structs ~f:(fun i ->
        without_readonly (Ain.get_struct_by_index ain i).name)
  in
  let delegate_names =
    Array.init sizes.nr_delegates ~f:(fun i ->
        without_readonly (Ain.get_delegate_by_index ain i).name)
  in
  {
    sizes;
    functions;
    struct_names;
    delegate_names;
    canonical_structs = canonical_indices struct_names;
    canonical_delegates = canonical_indices delegate_names;
  }

let find_base_function (base : base_info) name =
  List.hd (Hashtbl.find_multi base.functions name)

let canonical table i =
  if i >= 0 && i < Array.length table then table.(i) else i

(* The base AIN can record a function type or delegate type without its
   index, and the project can declare one as unknown_functype or
   unknown_delegate. Such a type matches any function type or delegate
   type. *)
let rec type_matches (base_info : base_info) ~(base : Ain.Type.t)
    (t : Ain.Type.t) =
  match (base, t) with
  | FuncType -1, FuncType _
  | Delegate -1, Delegate _
  | FuncType _, FuncType -1
  | Delegate _, Delegate -1 ->
      true
  | Struct b, Struct t | IFace b, IFace t ->
      canonical base_info.canonical_structs b
      = canonical base_info.canonical_structs t
  | Delegate b, Delegate t ->
      canonical base_info.canonical_delegates b
      = canonical base_info.canonical_delegates t
  | Ref b, Ref t | Array b, Array t | VarRef b, VarRef t | Option b, Option t ->
      type_matches base_info ~base:b t
  | _ -> Poly.equal base t

let types_match base_info ~(base : Ain.Variable.t list)
    (vars : Ain.Variable.t list) =
  List.equal
    (fun (b : Ain.Variable.t) (v : Ain.Variable.t) ->
      type_matches base_info ~base:b.value_type v.value_type)
    base vars

let parameters (f : Ain.Function.t) = List.take f.vars f.nr_args

(* The function of the base AIN that the resolved declaration [f] with the AIN
   name [name] is. In AIN v11+, the functions of a name are overloads, and [f]
   is the one with the types of its parameters. *)
let find_base_overload ain (base : base_info) (f : fundecl) name =
  let candidates = Hashtbl.find_multi base.functions name in
  if Ain.version ain < 11 then List.hd candidates
  else
    let vars = Layout.jaf_to_ain_variables f.params in
    List.find candidates ~f:(fun i ->
        let b = Ain.get_function_by_index ain i in
        b.nr_args = List.length vars
        && types_match base ~base:(parameters b) vars)

(* The functions of the base AIN with the name and the types of the function
   [i], in ascending order. In AIN v12, a function can have a readonly version,
   which follows it. *)
let function_versions ain (base : base_info) i =
  let f = Ain.get_function_by_index ain i in
  Hashtbl.find_multi base.functions (without_readonly f.name)
  |> List.filter ~f:(fun j ->
      let g = Ain.get_function_by_index ain j in
      g.nr_args = f.nr_args
      && type_matches base ~base:f.return_type g.return_type
      && types_match base ~base:(parameters f) (parameters g))

(* Binds declarations to the base AIN entries, and adds new entries only for
   selected declarations. The bodies that are not selected are removed, so a
   function with a body is selected. *)
let patch_allocator ain (base : base_info) (sel : selection) : Layout.allocator
    =
  let next_global = ref 0 in
  object
    method function_index (f : fundecl) name =
      match find_base_overload ain base f name with
      | Some i -> Some i
      | None ->
          if Option.is_some f.body then Some (Ain.add_function ain name).index
          else None

    (* A lambda is always a new function. *)
    method lambda_index name = (Ain.add_function ain name).index

    method generated_function_index f name =
      match find_base_overload ain base f name with
      | Some i -> i
      | None -> (Ain.add_function ain name).index

    (* Globals are bound by declaration order. verify_globals checks the
       names. *)
    method global_index (g : variable) ~group =
      let i = !next_global in
      next_global := i + variable_slots g;
      if i < base.sizes.nr_globals then i
      else if sel.rebuild_globals then (
        let index = Ain.add_global ?save_name:g.save_name ain g.name group in
        if variable_slots g = 2 then
          ignore (Ain.add_global ain "<void>" group : int);
        index)
      else
        compile_error
          (sprintf "New global %s requires --globals" g.name)
          (ASTVariable g)

    method global_group_index (gg : global_group) =
      let rec find i =
        if i >= Ain.nr_global_groups ain then None
        else if String.equal (Ain.get_global_group_name ain i) gg.name then
          Some i
        else find (i + 1)
      in
      match find 0 with
      | Some i -> i
      | None ->
          if sel.rebuild_globals then Ain.add_global_group ain gg.name
          else
            compile_error
              (sprintf "New global group %s requires --globals" gg.name)
              (ASTDeclaration (GlobalGroup gg))
  end

(* Gives the types of the base AIN their indices. A name that several entries
   have gets the index of the first. *)
let number_base_types (ctx : context) (base : base_info) =
  let number (numbering : numbering) names =
    Array.iteri names ~f:(fun i name ->
        ignore
          (Hashtbl.add numbering.numbers ~key:name ~data:i
            : [ `Ok | `Duplicate ]));
    numbering.next <- Array.length names
  in
  number ctx.struct_numbers base.struct_names;
  number ctx.functype_numbers
    (Array.init base.sizes.nr_functypes ~f:(fun i ->
         (Ain.get_functype_by_index ctx.ain i).name));
  number ctx.delegate_numbers base.delegate_names;
  number ctx.enum_numbers
    (Array.init base.sizes.nr_enums ~f:(Ain.get_enum_name ctx.ain))

(* A type that is not in the base AIN must be selected. *)
let check_new_types (ctx : context) (base : base_info) (sel : selection) decls =
  let check kind index nr selected name decl =
    if index >= nr && not (Hash_set.mem selected name) then
      compile_error
        (sprintf "New %s %s must be selected" kind name)
        (ASTDeclaration decl)
  in
  let struct_index name = (Hashtbl.find_exn ctx.structs name).index in
  List.iter decls ~f:(function
    | StructDef s as d ->
        check "struct" (struct_index s.name) base.sizes.nr_structs sel.structs
          s.name d
    | InterfaceDef i as d ->
        check "interface" (struct_index i.name) base.sizes.nr_structs
          sel.interfaces i.name d
    | FuncTypeDef f as d ->
        check "functype" (Option.value_exn f.index) base.sizes.nr_functypes
          sel.functypes f.name d
    | DelegateDef f as d ->
        check "delegate" (Option.value_exn f.index) base.sizes.nr_delegates
          sel.delegates f.name d
    | Enum { name = Some name; _ } as d ->
        check "enum" (Hashtbl.find_exn ctx.enums name).index base.sizes.nr_enums
          sel.enums name d
    | _ -> ())

(* The instances in the base AIN of the class template [name], by their type
   arguments. *)
let base_class_instances (base : base_info) name =
  Array.to_list base.struct_names
  |> List.dedup_and_sort ~compare:String.compare
  |> List.filter_map ~f:(fun instance ->
      match Template.parse_instance_name instance with
      | Some (t, args) when String.equal t name -> Some args
      | _ -> None)

(* The instances in the base AIN of the function template or the method
   template [t], with their indices and type arguments. *)
let base_function_instances (base : base_info) (t : fundecl) =
  let prefix = mangled_name t in
  Hashtbl.to_alist base.functions
  |> List.sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
  |> List.concat_map ~f:(fun (name, indices) ->
      match Template.parse_instance_name name with
      | Some (p, args) when String.equal p prefix ->
          List.map indices ~f:(fun i -> (i, args))
      | _ -> [])

(* The function templates and the method templates in the template table that
   [sel] selects. *)
let selected_function_templates (ctx : context) (sel : selection) =
  Hashtbl.data ctx.templates.function_templates
  |> List.concat
  |> List.filter ~f:(fun e ->
      let t = entry_fundecl e in
      Hash_set.mem sel.templates (t.class_name, t.name))

(* Makes the instances in the base AIN of the selected templates, which the
   code may not refer to. A target that selects only templates must select an
   instance in the base AIN. *)
let make_selected_instances (ctx : context) (base : base_info) (sel : selection)
    =
  let is_class_template name = Hashtbl.mem ctx.templates.classes name in
  let class_templates =
    Hash_set.to_list sel.structs
    @ List.filter_map (Hash_set.to_list sel.templates) ~f:fst
    |> List.filter ~f:is_class_template
    |> List.dedup_and_sort ~compare:String.compare
  in
  let function_templates =
    List.filter (selected_function_templates ctx sel) ~f:(fun e ->
        not (Option.exists (entry_fundecl e).class_name ~f:is_class_template))
  in
  List.iter sel.template_targets ~f:(fun (target, templates) ->
      let has_instances = function
        | Class_template name ->
            not (List.is_empty (base_class_instances base name))
        | Function_template (class_name, name) ->
            List.exists (Hashtbl.data ctx.templates.function_templates)
              ~f:(fun entries ->
                List.exists entries ~f:(fun e ->
                    let t = entry_fundecl e in
                    Option.equal String.equal t.class_name class_name
                    && String.equal t.name name
                    && not (List.is_empty (base_function_instances base t))))
      in
      if not (List.exists templates ~f:has_instances) then
        raise_message (sprintf "%s has no instances in the base AIN" target));
  List.iter class_templates ~f:(fun name ->
      let t = Hashtbl.find_exn ctx.templates.classes name in
      List.iter (base_class_instances base name) ~f:(fun args ->
          Declarations.instantiate_type ctx name args t.loc));
  List.iter function_templates ~f:(fun e ->
      let t = entry_fundecl e in
      List.iter (base_function_instances base t) ~f:(fun (i, args) ->
          if List.length args = List.length t.type_params then
            let f = Declarations.function_instance_signature ctx e args t.loc in
            if
              Option.equal Int.equal
                (find_base_overload ctx.ain base f (mangled_name f))
                (Some i)
            then
              ignore (Declarations.function_instance ctx e args t.loc : fundecl)))

(* The functions that the initializer of the base AIN class [s] stores in its
   vtable, by slot. The initializer allocates the vtable, and then stores each
   slot with DUP, PUSH slot, PUSH function, ASSIGN, POP. *)
let base_vtable ain (base : base_info) (s : Ain.Struct.t) =
  let name = without_readonly s.name in
  match
    List.find_map [ "2"; "0" ] ~f:(fun n ->
        find_base_function base (method_mangled_name name n))
  with
  | None -> None
  | Some i ->
      let dasm = Dasm.create ain in
      Dasm.jump dasm (Ain.get_function_by_index ain i).address;
      let is (op : Bytecode.opcode) =
        (not (Dasm.eof dasm))
        && Poly.equal (Bytecode.opcode_of_int (Dasm.opcode dasm)) op
      in
      let take op =
        if is op then (
          let arg =
            if Dasm.nr_args dasm > 0 then Int32.to_int_exn (Dasm.arg dasm 0)
            else 0
          in
          Dasm.next dasm;
          Some arg)
        else None
      in
      let rec find_alloc () =
        if Dasm.eof dasm || is FUNC || is ENDFUNC || is EOF then false
        else if is CALLHLL then (
          Dasm.next dasm;
          true)
        else (
          Dasm.next dasm;
          find_alloc ())
      in
      let rec slots acc =
        let ( let* ) = Option.( >>= ) in
        match
          let* _ = take DUP in
          let* slot = take PUSH in
          let* func = take PUSH in
          let* _ = take ASSIGN in
          let* _ = take POP in
          Some (slot, func)
        with
        | Some slot -> slots (slot :: acc)
        | None -> List.rev acc
      in
      if find_alloc () then Some (slots []) else None

(* Makes the vtable of each interface of the base AIN have the slots of the
   base AIN: the methods in the order of the declaration, and a slot for each
   version of a method. The methods must be the methods of the base AIN, in the
   order of the vtables of the classes of the base AIN. *)
let define_base_interfaces (ctx : context) (base : base_info) decls =
  let ain = ctx.ain in
  List.iter decls ~f:(function
    | InterfaceDef i ->
        let jaf_i = Hashtbl.find_exn ctx.structs i.name in
        if jaf_i.index < base.sizes.nr_structs then (
          let changed () =
            compile_error
              (sprintf "Methods of interface %s cannot be changed" i.name)
              (ASTDeclaration (InterfaceDef i))
          in
          let slots =
            List.concat_map jaf_i.vtable ~f:(fun e ->
                let f = entry_fundecl e in
                match find_base_overload ain base f (mangled_name f) with
                | Some index ->
                    List.map (function_versions ain base index) ~f:(fun _ -> e)
                | None -> changed ())
          in
          let prefix = method_mangled_name i.name "" in
          let nr_base_slots =
            Hashtbl.fold base.functions ~init:0 ~f:(fun ~key ~data n ->
                if String.is_prefix key ~prefix then n + List.length data else n)
          in
          if List.length slots <> nr_base_slots then changed ();
          (* A class of the base AIN that implements the interface. *)
          let implementation =
            List.find_map (List.range 0 base.sizes.nr_structs) ~f:(fun k ->
                let s = Ain.get_struct_by_index ain k in
                List.find_map s.interfaces ~f:(fun x ->
                    if x.struct_type = jaf_i.index then
                      Option.map (base_vtable ain base s) ~f:(fun vtable ->
                          (vtable, x.vtable_offset))
                    else None))
          in
          Option.iter implementation ~f:(fun (vtable, offset) ->
              List.iteri slots ~f:(fun k e ->
                  let suffix = "@" ^ (entry_fundecl e).name in
                  match
                    List.Assoc.find vtable (offset + k) ~equal:Int.equal
                  with
                  | Some func
                    when String.is_suffix
                           (Ain.get_function_by_index ain func).name ~suffix ->
                      ()
                  | _ -> changed ()));
          jaf_i.vtable <- slots)
    | _ -> ())

(* True if the function [f] of the class [instance], an instance of the class
   template [template], is selected. *)
let is_selected_member (sel : selection) ~template ~instance (f : fundecl) =
  let template_name = snd (Util.parse_qualified_name template) in
  let instance_name = snd (Util.parse_qualified_name instance) in
  Hash_set.exists sel.templates ~f:(fun (class_name, member) ->
      Option.equal String.equal class_name (Some template)
      && String.equal
           (Template.instance_member_name ~template_name ~instance_name member)
           f.name)

(* The template entry of the instance [f] of a function template or a method
   template. *)
let function_template_of (ctx : context) (f : fundecl) =
  List.find_map
    (Hashtbl.find_multi ctx.templates.function_instances (mangled_name f))
    ~f:(fun (e, i) -> if phys_equal i f then Some e else None)

(* Removes the bodies of an instance that the base AIN has, except the selected
   bodies. An instance that the base AIN does not have keeps its bodies, and
   its class is selected. Returns the selected auto-implemented accessors. *)
let select_instance_bodies (ctx : context) (base : base_info) (sel : selection)
    decls =
  match decls with
  | StructDef s :: _ ->
      let template =
        (Hashtbl.find_exn ctx.templates.type_instances s.name).template
      in
      let is_new =
        (Hashtbl.find_exn ctx.structs s.name).index >= base.sizes.nr_structs
      in
      if is_new || Hash_set.mem sel.structs template then
        Hash_set.add sel.structs s.name;
      let keep f =
        is_new || is_selected_member sel ~template ~instance:s.name f
      in
      let strip (f : fundecl) = if not (keep f) then f.body <- None in
      List.concat_map decls ~f:(function
        | Function f ->
            strip f;
            []
        | StructDef s ->
            List.concat_map s.decls ~f:(function
              | Constructor f | Destructor f | Method f ->
                  strip f;
                  []
              | Property p ->
                  List.filter_map p.accessors ~f:(fun a ->
                      strip a.func;
                      if a.is_auto && keep a.func then Some (p, a) else None)
              | AccessSpecifier _ | MemberDecl _ -> [])
        | _ -> [])
  | [ Function f ] ->
      let selected =
        Option.exists (function_template_of ctx f) ~f:(fun e ->
            let t = entry_fundecl e in
            Hash_set.mem sel.templates (t.class_name, t.name))
      in
      if
        (not selected)
        && Option.is_some (find_base_overload ctx.ain base f (mangled_name f))
      then f.body <- None;
      []
  | _ -> []

(* Removes the functions that have no index, and the properties and events
   that have an accessor without an index, from the tables of the context.
   Records in [unavailable] the hints that [add_hints] adds to errors about
   them. *)
let remove_unbound (ctx : context) unavailable =
  let record ~class_name name =
    let display, keys =
      match class_name with
      | Some c -> (c ^ "::" ^ name, [ c ^ "." ^ name; name ])
      | None -> (name, [ name ])
    in
    let message =
      sprintf
        "%s is declared in the project but is not in the base AIN. Select it \
         to add it."
        display
    in
    List.iter keys ~f:(fun key -> Hashtbl.set unavailable ~key ~data:message)
  in
  let is_bound entry =
    let f = entry_fundecl entry in
    if Option.is_none f.index then record ~class_name:f.class_name f.name;
    Option.is_some f.index
  in
  Hashtbl.filter_map_inplace ctx.functions ~f:(fun entries ->
      match List.filter entries ~f:is_bound with [] -> None | es -> Some es);
  Hashtbl.iter ctx.structs ~f:(fun s ->
      Hashtbl.filteri_inplace s.members ~f:(fun ~key:name ~data ->
          match data with
          | MemberProperty p
            when List.exists p.accessors ~f:(fun a ->
                     Option.is_none a.func.index) ->
              record ~class_name:(Some s.name) name;
              false
          | _ -> true))

(* The declarations without the functions that have no index, so that type
   analysis does not check their default argument values. *)
let bound decls =
  List.filter decls ~f:(function
    | Function { index = None; _ } -> false
    | _ -> true)

let rec add_hints unavailable = function
  | Error (msg, loc) -> (
      match String.chop_prefix msg ~prefix:"Undefined variable: " with
      | Some name -> (
          match Hashtbl.find unavailable name with
          | Some hint -> Error (msg ^ "\n" ^ hint, loc)
          | None -> Error (msg, loc))
      | None -> Error (msg, loc))
  | Message msg -> Message msg
  | ErrorList es -> ErrorList (List.map es ~f:(add_hints unavailable))

(* Binds each function of a .hll file to the function of the base AIN library
   with the same name and types. In AIN v11+, the functions of a name are
   overloads, and two of them can have the same types; they bind in order. *)
let bind_library (ctx : context) decls hll_name import_name =
  let library =
    Declarations.register_library ctx decls ~hll_name ~import_name
  in
  let functions =
    List.filter_map decls ~f:(function Function f -> Some f | _ -> None)
  in
  let lib_no =
    match Ain.get_library_index ctx.ain hll_name with
    | Some i -> i
    | None -> raise_message ("HLL libraries cannot be added: " ^ hll_name)
  in
  let lib = Ain.get_library_by_index ctx.ain lib_no in
  let version = Ain.version ctx.ain in
  let data_type t = Ain.Type.int_of_data_type version t in
  let same_types (pf : Ain.Library.Function.t) (bf : Ain.Library.Function.t) =
    data_type pf.return_type = data_type bf.return_type
    && List.equal
         (fun (a : Ain.Library.Argument.t) (b : Ain.Library.Argument.t) ->
           data_type a.value_type = data_type b.value_type)
         pf.arguments bf.arguments
  in
  let bound = Hash_set.create (module Int) in
  List.iter functions ~f:(fun f ->
      let display = hll_name ^ "." ^ f.name in
      let pf = Layout.jaf_to_ain_hll_function f in
      let same_name =
        Array.filter_mapi lib.functions ~f:(fun i bf ->
            if String.equal bf.name f.name then Some (i, bf) else None)
      in
      if Array.is_empty same_name then
        raise_message ("HLL functions cannot be added: " ^ display);
      match
        Array.find same_name ~f:(fun (i, bf) ->
            (not (Hash_set.mem bound i)) && same_types pf bf)
      with
      | Some (i, _) ->
          Hash_set.add bound i;
          f.index <- Some i
      | None ->
          compile_error
            (sprintf "Signature of %s does not match the base AIN" display)
            (ASTDeclaration (Function f)));
  library.index <- Some lib_no

(* The functions of the declarations, and the methods of their classes and
   interfaces. *)
let iter_functions decls ~f =
  let members =
    List.iter ~f:(function
      | Constructor fd | Destructor fd | Method fd -> f fd
      | Property p -> List.iter p.accessors ~f:(fun a -> f a.func)
      | AccessSpecifier _ | MemberDecl _ -> ())
  in
  List.iter decls ~f:(function
    | Function fd -> f fd
    | StructDef s -> members s.decls
    | InterfaceDef i -> members i.decls
    | Global _ | GlobalGroup _ | FuncTypeDef _ | DelegateDef _ | Enum _ -> ())

(* Checks also the functions that are not selected, because the code for calls
   uses the project declarations. Default argument values are not compared,
   because the existing code passes all arguments. *)
let verify_functions (ctx : context) (base : base_info) decls =
  iter_functions decls ~f:(fun fd ->
      match fd.index with
      | Some i when i >= 0 && i < base.sizes.nr_functions ->
          let b = Ain.get_function_by_index ctx.ain i in
          let p = Layout.jaf_to_ain_function fd b in
          if
            not
              (type_matches base ~base:b.return_type p.return_type
              && p.nr_args = b.nr_args
              && types_match base ~base:(parameters b) p.vars
              && Bool.equal p.is_label b.is_label)
          then
            let display =
              match fd.class_name with
              | Some c -> c ^ "::" ^ fd.name
              | None -> fd.name
            in
            compile_error
              (sprintf "Signature of %s does not match the base AIN" display)
              (ASTDeclaration (Function fd))
      | _ -> ())

let verify_functypes (ctx : context) (base : base_info) decls =
  let verify get nr (f : fundecl) node =
    let p = Layout.jaf_to_ain_functype f in
    if p.index < nr then
      let b : Ain.FunctionType.t = get ctx.ain p.index in
      if
        not
          (type_matches base ~base:b.return_type p.return_type
          && p.nr_arguments = b.nr_arguments
          && types_match base ~base:b.variables p.variables)
      then
        compile_error
          (sprintf "Signature of %s does not match the base AIN" f.name)
          node
  in
  List.iter decls ~f:(function
    | FuncTypeDef f as d ->
        verify Ain.get_functype_by_index base.sizes.nr_functypes f
          (ASTDeclaration d)
    | DelegateDef f as d ->
        verify Ain.get_delegate_by_index base.sizes.nr_delegates f
          (ASTDeclaration d)
    | _ -> ())

(* True if the body of [f] is compiled: the definition of the function has a
   body. *)
let is_compiled ctx (f : fundecl) =
  match function_entry_of ctx f with
  | Some { def = Some def; _ } -> Option.is_some def.body
  | _ -> false

let update_structs (ctx : context) (base : base_info) (sel : selection) decls =
  (* The index of the first function of [s] that [pick] gives, if its body is
     compiled. *)
  let compiled_index (s : structdecl) pick =
    List.find_map s.decls ~f:pick
    |> Option.filter ~f:(is_compiled ctx)
    |> Option.bind ~f:(fun (f : fundecl) -> f.index)
  in
  let constructor = function
    | Constructor ({ params = []; _ } as f) -> Some f
    | _ -> None
  in
  let destructor = function Destructor f -> Some f | _ -> None in
  List.iter decls ~f:(function
    | StructDef s ->
        let jaf_s = Hashtbl.find_exn ctx.structs s.name in
        let b = Ain.get_struct_by_index ctx.ain jaf_s.index in
        let has_ctor = Initializers.has_constructor s in
        let ctor_selected =
          List.exists s.decls ~f:(function
            | Constructor f -> is_compiled ctx f
            | _ -> false)
        in
        let struct_selected = Hash_set.mem sel.structs s.name in
        let base_initializer =
          find_base_function base (method_mangled_name s.name "2")
        in
        let error message =
          compile_error message (ASTDeclaration (StructDef s))
        in
        if jaf_s.index < base.sizes.nr_structs then (
          let interfaces =
            List.map jaf_s.interfaces ~f:(fun (i, vtable_offset) ->
                Ain.Struct.{ struct_type = i.index; vtable_offset })
          in
          if
            not
              (List.is_prefix interfaces ~prefix:b.interfaces ~equal:Poly.equal)
          then
            error
              (sprintf "Existing interfaces of %s must keep their order" s.name);
          if
            List.length interfaces > List.length b.interfaces
            && not struct_selected
          then
            error
              (sprintf "New interfaces of %s require selecting %s" s.name s.name);
          let project_members = Layout.jaf_to_ain_members s in
          let nb = List.length b.members in
          let keeps_base_members =
            List.length project_members >= nb
            && List.for_all2_exn (List.take project_members nb) b.members
                 ~f:(fun (x : Ain.Variable.t) y ->
                   String.equal x.name y.name
                   && type_matches base ~base:y.value_type x.value_type)
          in
          if not keeps_base_members then
            error
              (sprintf
                 "Existing members of %s must keep their name, type, and order"
                 s.name);
          if List.length project_members > nb && not struct_selected then
            error
              (sprintf "New members of %s require selecting %s" s.name s.name);
          let members = b.members @ List.drop project_members nb in
          (* AIN version 1 has no S@2. The constructor body allocates the
              member arrays. *)
          if
            Ain.version ctx.ain >= 2
            && Option.is_some base_initializer
            && not has_ctor
          then error (sprintf "Constructor of %s cannot be removed" s.name);
          let constructor =
            Option.value (compiled_index s constructor) ~default:b.constructor
          in
          let destructor =
            Option.value (compiled_index s destructor) ~default:b.destructor
          in
          Ain.write_struct ctx.ain
            { b with members; constructor; destructor; interfaces });
        (* Without S@2 in the base AIN, the new S@2 and the call to it in the
           constructor must be compiled together. *)
        if
          has_ctor
          && Option.is_none base_initializer
          && not (Bool.equal struct_selected ctor_selected)
        then
          let _, name = Util.parse_qualified_name s.name in
          error
            (sprintf "%s and %s::%s must be selected together" s.name s.name
               name)
    | _ -> ())

let base_group_name ain (g : Ain.Global.t) =
  if Ain.version ain < 5 || g.group_index < 0 then None
  else Some (Ain.get_global_group_name ain g.group_index)

let verify_globals (ctx : context) (base : base_info) decls =
  let project_globals =
    List.concat_map decls ~f:global_vars_with_group
    |> List.filter ~f:(fun ((v : variable), _) -> not v.is_const)
  in
  List.iter project_globals ~f:(fun (v, group) ->
      let i = Option.value_exn v.index in
      if i < base.sizes.nr_globals then
        let b = Ain.get_global_entry ctx.ain i in
        if
          not
            (String.equal v.name b.variable.name
            && type_matches base ~base:b.variable.value_type
                 (jaf_to_ain_type v.type_spec.ty)
            && Option.equal String.equal group (base_group_name ctx.ain b))
        then
          compile_error
            (sprintf "Global %s does not match the base AIN" v.name)
            (ASTVariable v));
  let nr_slots =
    List.sum (module Int) project_globals ~f:(fun (v, _) -> variable_slots v)
  in
  if nr_slots < base.sizes.nr_globals then
    raise_message
      "Existing globals must keep their name, type, order, and group"

(* The code generator selects instructions by the minor version, and the base
   AIN gives only its lower limit. *)
let set_minor_version base (pje : Pje.t) =
  if pje.ain_version <> Ain.version base then
    raise_message
      (sprintf "_AINVERSION %d does not match the base AIN version %d"
         pje.ain_version (Ain.version base));
  if pje.ain_minor_version < Ain.minor_version base then
    raise_message
      (sprintf "_AINMINORVERSION %d is lower than the base AIN version %d.%d"
         pje.ain_minor_version (Ain.version base) (Ain.minor_version base));
  Ain.set_minor_version base pje.ain_minor_version

let parse_source ctx read_file src =
  let parser =
    match src.kind with `Jaf -> Parser.jaf | `Hll _ -> Parser.hll
  in
  Compile.parse_file ctx parser src.path (fun _ -> read_file src)

(* True if the code generator compiles a body of the declaration. A class is
   compiled as a whole: the code generator compiles the functions that have
   bodies. *)
let has_body decl =
  let has_body (fd : fundecl) = Option.is_some fd.body in
  match decl with
  | Function fd -> has_body fd
  | StructDef s ->
      List.exists s.decls ~f:(function
        | Constructor fd | Destructor fd | Method fd -> has_body fd
        | Property p -> List.exists p.accessors ~f:(fun a -> has_body a.func)
        | AccessSpecifier _ | MemberDecl _ -> false)
  | _ -> false

(* The declarations of each source that have bodies to compile, in source
   order. *)
let selected_bodies entries =
  List.filter entries ~f:(fun e -> has_body e.decl)
  |> List.stable_sort ~compare:(fun a b ->
      Poly.compare (a.src_no, a.ord) (b.src_no, b.ord))
  |> List.group ~break:(fun a b -> a.src_no <> b.src_no)
  |> List.map ~f:(fun group ->
      ((List.hd_exn group).src, List.map group ~f:(fun e -> e.decl)))

(* The state of the passes after registration. *)
type state = {
  ctx : context;
  base : base_info;
  sel : selection;
  allocator : Layout.allocator;
  unavailable : (string, string) Hashtbl.t;
}

(* Prepares the resolved declarations for type analysis, like
   Compile.define_declarations, and binds them to the base AIN. The functions
   that are not bound are removed from the tables of the context. *)
let define_declarations st decls ~auto_accessors =
  Declarations.define_classes st.ctx decls;
  List.iter auto_accessors ~f:(fun (p, a) -> AutoAccessor.generate_accessor p a);
  Layout.layout ~allocator:st.allocator st.ctx decls;
  remove_unbound st.ctx st.unavailable;
  let decls = bound decls in
  verify_functions st.ctx st.base decls;
  verify_functypes st.ctx st.base decls;
  update_structs st.ctx st.base st.sel decls

(* The initializers of the classes of [decls] whose code is compiled, and the
   declarations of the initializers S@2 of the base AIN that the compiled
   constructors call. The initializers are registered and laid out. *)
let struct_initializers st decls =
  Initializers.insert_initializer_calls decls;
  let in_base (f : fundecl) =
    Option.is_some (find_base_function st.base (mangled_name f))
  in
  List.filter_map decls ~f:(function
    | StructDef s ->
        let f = Initializers.struct_initializer st.ctx s in
        if
          Hash_set.mem st.sel.structs s.name
          && (Initializers.is_needed s f || in_base f)
        then Some f
        else if String.equal f.name "2" && in_base f then (
          f.body <- None;
          Some f)
        else None
    | _ -> None)

let define_initializers st initializers =
  let generated =
    Declarations.register st.ctx
      (List.map initializers ~f:(fun f -> Function f))
  in
  Declarations.resolve st.ctx generated;
  Layout.layout ~allocator:st.allocator st.ctx generated;
  List.filter_map initializers ~f:(fun f ->
      Option.map f.body ~f:(fun _ -> Function f))

let check_types st decls =
  try TypeAnalysis.check_types_exn st.ctx decls
  with Compile_error e ->
    Base.raise (Compile_error (add_hints st.unavailable e))

(* Takes the instances that are made since the last call, removes their bodies
   that are not selected, and prepares them for type analysis together with
   [decls]. Returns [decls] and the declarations of each instance, without the
   functions that are not bound. The functions of the instances have no index
   before this, so the instances are bound together with the declarations
   that make them. *)
let define_with_instances ?(auto_accessors = []) st decls =
  let instances = Declarations.take_instances st.ctx in
  let auto_accessors =
    auto_accessors
    @ List.concat_map instances
        ~f:(select_instance_bodies st.ctx st.base st.sel)
  in
  define_declarations st (decls @ List.concat instances) ~auto_accessors;
  (bound decls, List.map instances ~f:bound)

(* The source file of the template of an instance: the file of the first
   function definition outside of a class, or of the class. *)
let instance_debug_path sources decls =
  let file (loc : location) = (fst loc).pos_fname in
  let path =
    match
      List.find_map decls ~f:(function
        | Function ({ body = Some _; _ } as f) -> Some (file f.loc)
        | _ -> None)
    with
    | Some f -> f
    | None -> (
        match
          List.find_map decls ~f:(function StructDef s -> Some s | _ -> None)
        with
        | Some s -> file s.loc
        | None -> "")
  in
  Option.value_map ~default:""
    (List.find sources ~f:(fun s -> String.equal s.path path))
    ~f:(fun s -> s.debug_path)

(* The code of a replaced function is also the code of its other versions. *)
let update_function_versions ain (base : base_info) base_functions =
  Array.iteri base_functions ~f:(fun i (b : Ain.Function.t) ->
      let f = Ain.get_function_by_index ain i in
      if f.address <> b.address then
        List.iter (function_versions ain base i) ~f:(fun j ->
            if j <> i then
              let name = (Ain.get_function_by_index ain j).name in
              Ain.write_function ain { f with index = j; name }))

let apply ~base ~pje ~sources ~targets ~globals ~keep_crc ~read_file ~debug_info
    =
  (* Validate the base AIN and the options. *)
  let version = Ain.version base in
  if version < 1 || (version > 8 && version <> 11 && version <> 12) then
    raise_message (sprintf "AIN version %d is not supported" version);
  if
    List.is_empty targets && (not globals)
    && not (List.exists sources ~f:is_selected_source)
  then raise_message "No patch targets specified";
  set_minor_version base pje;
  Option.iter debug_info ~f:(fun di ->
      match DebugInfo.last_address di with
      | Some addr when addr >= Ain.code_size base ->
          raise_message
            "debug_info.json has mappings past the end of the base AIN code"
      | _ -> ());
  let ctx = create_context base in
  let base_info = base_info base in
  (* Parse the sources. *)
  let jafs, hlls =
    List.partition_map
      (List.mapi sources ~f:(fun src_no src ->
           (src_no, src, parse_source ctx read_file src)))
      ~f:(fun (src_no, src, decls) ->
        match src.kind with
        | `Jaf ->
            First
              (List.mapi decls ~f:(fun ord decl -> { decl; src; src_no; ord }))
        | `Hll import_name ->
            let hll_name =
              Stdlib.Filename.(chop_extension (basename src.path))
            in
            Second (hll_name, import_name, decls))
  in
  let project, extras =
    List.partition_tf (List.concat jafs) ~f:(fun e ->
        match e.src.origin with
        | `Project | `Project_selected -> true
        | `Extra -> false)
  in
  let keys =
    Declarations.function_keys ctx
      (List.map (project @ extras) ~f:(fun e -> e.decl))
  in
  (* Replace the project declarations with the --source declarations. *)
  let entries = replace_declarations keys project extras in
  (* Select the patch targets. *)
  let sel =
    {
      functions = Hashtbl.Poly.create ();
      templates = Hash_set.Poly.create ();
      template_targets = [];
      structs = Hash_set.create (module String);
      functypes = Hash_set.create (module String);
      delegates = Hash_set.create (module String);
      interfaces = Hash_set.create (module String);
      enums = Hash_set.create (module String);
      rebuild_globals =
        globals
        || List.exists (project @ extras) ~f:(fun e ->
            is_selected_source e.src && declares_globals e.decl);
    }
  in
  let funcs = functions_of keys entries in
  select_from_sources sel funcs entries;
  let idx = build_name_index sel keys funcs entries in
  List.iter targets ~f:(select_target sel idx);
  (* Remove the bodies that are not selected. *)
  let entries = strip_bodies sel keys funcs entries in
  let auto_accessors = selected_auto_accessors sel keys entries in
  if version = 1 then check_v1_restrictions sel;
  (* Register the declarations. The types get the indices of the base AIN.
     The templates stay in the template table. *)
  number_base_types ctx base_info;
  let entries =
    List.concat_map entries ~f:(fun e ->
        List.map (Declarations.register ctx [ e.decl ]) ~f:(fun decl ->
            { e with decl }))
  in
  let decls = List.map entries ~f:(fun e -> e.decl) in
  check_new_types ctx base_info sel decls;
  Declarations.resolve ctx decls;
  make_selected_instances ctx base_info sel;
  define_base_interfaces ctx base_info decls;
  (* Bind the declarations to the base AIN entries, and write the new
     entries. *)
  let st =
    {
      ctx;
      base = base_info;
      sel;
      allocator = patch_allocator base base_info sel;
      unavailable = Hashtbl.create (module String);
    }
  in
  let decls, instances = define_with_instances st decls ~auto_accessors in
  List.iter hlls ~f:(fun (hll_name, import_name, hll) ->
      Declarations.resolve_hll ctx hll;
      bind_library ctx hll hll_name import_name);
  verify_globals ctx base_info decls;
  (* Generate the initializers and analyze the declarations. *)
  let class_initializers =
    struct_initializers st (decls @ List.concat instances)
  in
  let global_initializer =
    let f = Initializers.global_initializer ctx decls in
    if
      sel.rebuild_globals
      && ((not (Option.exists f.body ~f:List.is_empty))
         || Option.is_some (find_base_function base_info (mangled_name f)))
    then [ f ]
    else []
  in
  let initializers =
    define_initializers st (global_initializer @ class_initializers)
  in
  check_types st (decls @ List.concat instances @ initializers);
  (* Analyzing an instance can make more instances. *)
  let rec analyze_instances acc =
    match define_with_instances st [] with
    | _, [] -> List.rev acc
    | _, instances ->
        let initializers =
          define_initializers st
            (struct_initializers st (List.concat instances))
        in
        check_types st (List.concat instances @ initializers);
        analyze_instances ((instances, initializers) :: acc)
  in
  let more = analyze_instances [] in
  let instances = instances @ List.concat_map more ~f:fst in
  let initializers = initializers @ List.concat_map more ~f:snd in
  let all_decls = decls @ List.concat instances @ initializers in
  ConstEval.evaluate_constant_expressions ctx all_decls;
  VariableAlloc.allocate_variables ctx all_decls;
  if sel.rebuild_globals then (
    Ain.clear_global_initvals base;
    GlobalInit.write_initvals ctx decls);
  (* Generate the code. *)
  let base_functions =
    Array.init base_info.sizes.nr_functions ~f:(Ain.get_function_by_index base)
  in
  let debug_info = Option.value debug_info ~default:(DebugInfo.create ()) in
  let compile_block debug_path block =
    if not (List.is_empty block) then (
      SanityCheck.check_invariants ctx block;
      DebugInfo.begin_source debug_info debug_path;
      Compile.generate_code ctx block debug_info)
  in
  List.iter (selected_bodies entries) ~f:(fun (src, block) ->
      compile_block src.debug_path block);
  List.iter instances ~f:(fun decls ->
      compile_block
        (instance_debug_path sources decls)
        (List.filter decls ~f:has_body));
  let enums =
    List.filter decls ~f:(function
      | Enum { name = Some name; _ } -> Hash_set.mem sel.enums name
      | _ -> false)
  in
  compile_block "" (initializers @ enums);
  if version >= 12 then update_function_versions base base_info base_functions;
  if keep_crc then
    Array.iteri base_functions ~f:(fun i b ->
        let f = Ain.get_function_by_index base i in
        if not (Int32.equal f.crc b.crc) then
          Ain.write_function base { f with crc = b.crc })
