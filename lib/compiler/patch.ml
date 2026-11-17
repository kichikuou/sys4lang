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
   auto-implemented accessor gets its body only if it is selected. *)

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

(* A method definition outside of its class. *)
let is_method_definition keys decl =
  match (decl, keys decl) with
  | Function _, [ ({ Declarations.class_name = Some _; _ }, _) ] -> true
  | _ -> false

let global_vars_with_group decl =
  match decl with
  | Global ds -> List.map ds.vars ~f:(fun v -> (v, None))
  | GlobalGroup gg ->
      List.concat_map gg.vardecls ~f:(fun ds ->
          List.map ds.vars ~f:(fun v -> (v, Some gg.name)))
  | _ -> []

(* Replaces each declaration in [project] with the declaration of the same kind
   and name in [extras], and returns [project] followed by the remaining
   [extras]. Functions match by key, and globals match by variable.
   Declarations in [extras] do not replace other declarations in [extras]. *)
let replace_declarations keys project extras =
  (* Collect the declarations in [extras] by kind and name. *)
  let ext_structs = Hashtbl.create (module String) in
  let ext_funcs = Hash_set.Poly.create () in
  let ext_functypes = Hash_set.create (module String) in
  let ext_delegates = Hash_set.create (module String) in
  let ext_globals = Hashtbl.create (module String) in
  List.iter extras ~f:(fun e ->
      match e.decl with
      | StructDef s -> (
          match Hashtbl.add ext_structs ~key:s.name ~data:e with
          | `Duplicate ->
              compile_error
                (s.name ^ " is already declared")
                (ASTDeclaration e.decl)
          | `Ok -> ())
      | Function _ ->
          List.iter (keys e.decl) ~f:(fun (key, _) ->
              Hash_set.add ext_funcs key)
      | FuncTypeDef fd -> Hash_set.add ext_functypes fd.name
      | DelegateDef fd -> Hash_set.add ext_delegates fd.name
      | Global _ | GlobalGroup _ ->
          List.iter (global_vars_with_group e.decl) ~f:(fun (v, group) ->
              match Hashtbl.add ext_globals ~key:v.name ~data:(v, group) with
              | `Duplicate ->
                  compile_error "duplicate global definition" (ASTVariable v)
              | `Ok -> ())
      | InterfaceDef _ | Enum _ -> ());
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
            | Some ext -> Some ext
            | None -> Some e)
        | Function _ ->
            if
              List.exists (keys e.decl) ~f:(fun (key, _) ->
                  Hash_set.mem ext_funcs key)
            then None
            else Some e
        | FuncTypeDef fd ->
            if Hash_set.mem ext_functypes fd.name then None else Some e
        | DelegateDef fd ->
            if Hash_set.mem ext_delegates fd.name then None else Some e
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
        | InterfaceDef _ | Enum _ -> Some e)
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

(* The declarations that the patch compiles or adds. [functions] maps function
   keys to the declarations whose bodies are compiled. *)
type selection = {
  functions : (Declarations.function_key, fundecl * source) Hashtbl.t;
  structs : string Hash_set.t;
  functypes : string Hash_set.t;
  delegates : string Hash_set.t;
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
        match Hashtbl.find sel.functions f.key with
        | Some (_, prev_src) -> defined_twice f.key prev_src f.entry.src
        | None -> Hashtbl.set sel.functions ~key:f.key ~data:(f.fd, f.entry.src));
  List.iter entries ~f:(fun e ->
      if is_selected_source e.src then
        match e.decl with
        | StructDef s -> Hash_set.add sel.structs s.name
        | FuncTypeDef fd -> Hash_set.add sel.functypes fd.name
        | DelegateDef fd -> Hash_set.add sel.delegates fd.name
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
  global_names : string Hash_set.t;
  class_consts : string Hash_set.t;
  enum_names : string Hash_set.t;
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
      global_names = Hash_set.create (module String);
      class_consts = Hash_set.create (module String);
      enum_names = Hash_set.create (module String);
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
      | Global _ -> ()
      | GlobalGroup gg -> Hash_set.add idx.global_names gg.name
      | Enum { name = Some name; _ } -> Hash_set.add idx.enum_names name
      | Enum { name = None; _ } | Function _ | InterfaceDef _ -> ());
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
  (* Selects the functions of [keys] that are defined. *)
  let select keys =
    List.fold keys ~init:`No_definition ~f:(fun result key ->
        if Hashtbl.mem sel.functions key then `Selected
        else
          match Hashtbl.find idx.definitions key with
          | Some (Some (fd, src)) ->
              Hashtbl.set sel.functions ~key ~data:(fd, src);
              `Selected
          | _ -> result)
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
    else if Hash_set.mem idx.enum_names target then
      raise_message "Enum types are not supported"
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
      let others =
        List.filter_map
          [
            (Hashtbl.mem idx.struct_decls target, sel.structs);
            (Hash_set.mem idx.functype_names target, sel.functypes);
            (Hash_set.mem idx.delegate_names target, sel.delegates);
          ]
          ~f:(fun (found, set) -> if found then Some set else None)
      in
      List.iter others ~f:(fun set -> Hash_set.add set target);
      match func with
      | Some `Selected -> ()
      | Some `No_definition when List.is_empty others -> no_definition ()
      | None when List.is_empty others -> unknown ()
      | Some `No_definition | None -> ())

(* Removes the bodies that are not selected. Returns the entries without the
   out-of-class method definitions that have no body: such a definition only
   repeats the in-class declaration, and causes an error if a replacement class
   does not declare the method. *)
let strip_bodies (sel : selection) keys funcs entries =
  List.iter funcs ~f:(fun f ->
      if Option.is_some f.fd.body && not (is_selected sel f.key f.fd) then
        f.fd.body <- None);
  List.filter entries ~f:(fun e ->
      match e.decl with
      | Function fd ->
          Option.is_some fd.body || not (is_method_definition keys e.decl)
      | _ -> true)

(* The selected auto-implemented accessors, with their properties. *)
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

(* The base AIN before the patch. An index below the size of a table refers to
   an existing entry, and other indices refer to entries that the patch adds.
   [functions] maps a name to the indices of the functions of the name, in
   ascending order. *)
type base_info = {
  sizes : Layout.table_sizes;
  functions : (string, int list) Hashtbl.t;
}

let base_info ain =
  let sizes = Layout.table_sizes ain in
  let functions = Hashtbl.create (module String) in
  for i = sizes.nr_functions - 1 downto 0 do
    Hashtbl.add_multi functions ~key:(Ain.get_function_by_index ain i).name
      ~data:i
  done;
  { sizes; functions }

let find_base_function (base : base_info) name =
  List.hd (Hashtbl.find_multi base.functions name)

(* The base AIN can record a function type or delegate type without its
   index, and the project can declare one as unknown_functype or
   unknown_delegate. Such a type matches any function type or delegate
   type. *)
let rec type_matches ~(base : Ain.Type.t) (t : Ain.Type.t) =
  match (base, t) with
  | FuncType -1, FuncType _
  | Delegate -1, Delegate _
  | FuncType _, FuncType -1
  | Delegate _, Delegate -1 ->
      true
  | Ref b, Ref t | Array b, Array t | VarRef b, VarRef t | Option b, Option t ->
      type_matches ~base:b t
  | _ -> Poly.equal base t

let types_match ~(base : Ain.Variable.t list) (vars : Ain.Variable.t list) =
  List.equal
    (fun (b : Ain.Variable.t) (v : Ain.Variable.t) ->
      type_matches ~base:b.value_type v.value_type)
    base vars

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
        && types_match ~base:(List.take b.vars b.nr_args) vars)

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

    method generated_function_index _ name =
      match find_base_function base name with
      | Some i -> i
      | None -> (Ain.add_function ain name).index

    (* Globals are bound by declaration order. verify_globals checks the
       names. *)
    method global_index (g : variable) ~group =
      let i = !next_global in
      next_global := i + variable_slots g;
      if i < base.sizes.nr_globals then i
      else if sel.rebuild_globals then (
        let index = Ain.add_global ?name2:g.name2 ain g.name group in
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

(* Gives the types of the base AIN their indices. *)
let number_base_types (ctx : context) (base : base_info) =
  let number (numbering : numbering) nr name_of_index =
    for i = 0 to nr - 1 do
      Hashtbl.add_exn numbering.numbers ~key:(name_of_index i) ~data:i
    done;
    numbering.next <- nr
  in
  number ctx.struct_numbers base.sizes.nr_structs (fun i ->
      (Ain.get_struct_by_index ctx.ain i).name);
  number ctx.functype_numbers base.sizes.nr_functypes (fun i ->
      (Ain.get_functype_by_index ctx.ain i).name);
  number ctx.delegate_numbers base.sizes.nr_delegates (fun i ->
      (Ain.get_delegate_by_index ctx.ain i).name)

(* A type that is not in the base AIN must be selected. *)
let check_new_types (ctx : context) (base : base_info) (sel : selection) decls =
  let check kind index nr selected name decl =
    if index >= nr && not (Hash_set.mem selected name) then
      compile_error
        (sprintf "New %s %s must be selected" kind name)
        (ASTDeclaration decl)
  in
  List.iter decls ~f:(function
    | StructDef s as d ->
        check "struct" (Hashtbl.find_exn ctx.structs s.name).index
          base.sizes.nr_structs sel.structs s.name d
    | FuncTypeDef f as d ->
        check "functype" (Option.value_exn f.index) base.sizes.nr_functypes
          sel.functypes f.name d
    | DelegateDef f as d ->
        check "delegate" (Option.value_exn f.index) base.sizes.nr_delegates
          sel.delegates f.name d
    | _ -> ())

(* Removes the functions that have no index, and the properties and events
   that have an accessor without an index. Records in [unavailable] the hints
   that [add_hints] adds to errors about them. The functions are also removed
   from [decls], so that type analysis does not check their default argument
   values. *)
let remove_unbound (ctx : context) unavailable decls =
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
          | _ -> true));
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

(* Checks also the functions that are not selected, because the code for calls
   uses the project declarations. Default argument values are not compared,
   because the existing code passes all arguments. *)
let verify_functions (ctx : context) (base : base_info) funcs =
  List.iter funcs ~f:(fun { key; fd; _ } ->
      match fd.index with
      | Some i when i >= 0 && i < base.sizes.nr_functions ->
          let b = Ain.get_function_by_index ctx.ain i in
          let p = Layout.jaf_to_ain_function fd b in
          if
            not
              (type_matches ~base:b.return_type p.return_type
              && p.nr_args = b.nr_args
              && types_match ~base:(List.take b.vars b.nr_args) p.vars
              && Bool.equal p.is_label b.is_label)
          then
            compile_error
              (sprintf "Signature of %s does not match the base AIN"
                 (display_name key))
              (ASTDeclaration (Function fd))
      | _ -> ())

let verify_functypes (ctx : context) (base : base_info) decls =
  let verify get nr (f : fundecl) node =
    let p = Layout.jaf_to_ain_functype f in
    if p.index < nr then
      let b : Ain.FunctionType.t = get ctx.ain p.index in
      if
        not
          (type_matches ~base:b.return_type p.return_type
          && p.nr_arguments = b.nr_arguments
          && types_match ~base:b.variables p.variables)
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

(* True if the body of [f] is compiled. The bodies that are not selected are
   removed before registration, so the entry of a selected function has a
   definition. *)
let is_compiled ctx (f : fundecl) =
  match function_entry_of ctx f with
  | Some { def = Some _; _ } -> true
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
        let index = (Hashtbl.find_exn ctx.structs s.name).index in
        let b = Ain.get_struct_by_index ctx.ain index in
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
        if index < base.sizes.nr_structs then (
          let project_members = Layout.jaf_to_ain_members s in
          let nb = List.length b.members in
          let keeps_base_members =
            List.length project_members >= nb
            && List.for_all2_exn (List.take project_members nb) b.members
                 ~f:(fun (x : Ain.Variable.t) y ->
                   String.equal x.name y.name
                   && type_matches ~base:y.value_type x.value_type)
          in
          if not keeps_base_members then
            compile_error
              (sprintf
                 "Existing members of %s must keep their name, type, and order"
                 s.name)
              (ASTDeclaration (StructDef s));
          if List.length project_members > nb && not struct_selected then
            compile_error
              (sprintf "New members of %s require selecting %s" s.name s.name)
              (ASTDeclaration (StructDef s));
          let members = b.members @ List.drop project_members nb in
          (* AIN version 1 has no S@2. The constructor body allocates the
              member arrays. *)
          if
            Ain.version ctx.ain >= 2
            && Option.is_some base_initializer
            && not has_ctor
          then
            compile_error
              (sprintf "Constructor of %s cannot be removed" s.name)
              (ASTDeclaration (StructDef s));
          let constructor =
            Option.value (compiled_index s constructor) ~default:b.constructor
          in
          let destructor =
            Option.value (compiled_index s destructor) ~default:b.destructor
          in
          Ain.write_struct ctx.ain { b with members; constructor; destructor });
        (* Without S@2 in the base AIN, the new S@2 and the call to it in the
           constructor must be compiled together. *)
        if
          has_ctor
          && Option.is_none base_initializer
          && not (Bool.equal struct_selected ctor_selected)
        then
          let _, name = Util.parse_qualified_name s.name in
          compile_error
            (sprintf "%s and %s::%s must be selected together" s.name s.name
               name)
            (ASTDeclaration (StructDef s))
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
            && type_matches ~base:b.variable.value_type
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

(* The declarations of each source that have bodies to compile, in source
   order. A class is compiled as a whole: the code generator compiles the
   functions that have bodies. *)
let selected_bodies entries =
  let has_body (fd : fundecl) = Option.is_some fd.body in
  List.filter entries ~f:(fun e ->
      match e.decl with
      | Function fd -> has_body fd
      | StructDef s ->
          List.exists s.decls ~f:(function
            | Constructor fd | Destructor fd | Method fd -> has_body fd
            | Property p ->
                List.exists p.accessors ~f:(fun a -> has_body a.func)
            | AccessSpecifier _ | MemberDecl _ -> false)
      | _ -> false)
  |> List.stable_sort ~compare:(fun a b ->
      Poly.compare (a.src_no, a.ord) (b.src_no, b.ord))
  |> List.group ~break:(fun a b -> a.src_no <> b.src_no)
  |> List.map ~f:(fun group ->
      ((List.hd_exn group).src, List.map group ~f:(fun e -> e.decl)))

let apply ~base ~pje ~sources ~targets ~globals ~keep_crc ~read_file ~debug_info
    =
  (* Validate the base AIN and the options. *)
  let version = Ain.version base in
  if version < 1 || (version > 8 && version <> 11) then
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
      structs = Hash_set.create (module String);
      functypes = Hash_set.create (module String);
      delegates = Hash_set.create (module String);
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
  let funcs = functions_of keys entries in
  let auto_accessors = selected_auto_accessors sel keys entries in
  if version = 1 then check_v1_restrictions sel;
  (* Register the declarations. The types get the indices of the base AIN. *)
  number_base_types ctx base_info;
  let decls = List.map entries ~f:(fun e -> e.decl) in
  let decls = Declarations.register ctx decls in
  check_new_types ctx base_info sel decls;
  Declarations.resolve ctx decls;
  Declarations.define_classes ctx decls;
  List.iter auto_accessors ~f:(fun (p, a) -> AutoAccessor.generate_accessor p a);
  (* Bind the declarations to the base AIN entries, and write the new
     entries. *)
  let unavailable = Hashtbl.create (module String) in
  let allocator = patch_allocator base base_info sel in
  Layout.layout ~allocator ctx decls;
  let decls = remove_unbound ctx unavailable decls in
  List.iter hlls ~f:(fun (hll_name, import_name, hll) ->
      Declarations.resolve_hll ctx hll;
      bind_library ctx hll hll_name import_name);
  (* Verify the declarations against the base AIN. *)
  verify_functions ctx base_info funcs;
  verify_functypes ctx base_info decls;
  update_structs ctx base_info sel decls;
  verify_globals ctx base_info decls;
  (* Generate the initializers and analyze the declarations. *)
  Initializers.insert_initializer_calls decls;
  let in_base (f : fundecl) =
    Option.is_some (find_base_function base_info (mangled_name f))
  in
  let struct_initializers =
    List.filter_map decls ~f:(function
      | StructDef s ->
          let f = Initializers.struct_initializer ctx s in
          if
            Hash_set.mem sel.structs s.name
            && (Initializers.is_needed s f || in_base f)
          then Some f
          else if String.equal f.name "2" && in_base f then (
            (* The constructor calls the S@2 of the base AIN. *)
            f.body <- None;
            Some f)
          else None
      | _ -> None)
  in
  let global_initializer =
    let f = Initializers.global_initializer ctx decls in
    if
      sel.rebuild_globals
      && ((not (Option.exists f.body ~f:List.is_empty)) || in_base f)
    then [ f ]
    else []
  in
  let generated =
    List.map (struct_initializers @ global_initializer) ~f:(fun f -> Function f)
  in
  let generated = Declarations.register ctx generated in
  Declarations.resolve ctx generated;
  Layout.layout ~allocator ctx generated;
  let initializers =
    List.filter_map (global_initializer @ struct_initializers) ~f:(fun f ->
        Option.map f.body ~f:(fun _ -> Function f))
  in
  let all_decls = decls @ initializers in
  (try TypeAnalysis.check_types_exn ctx all_decls
   with Compile_error e ->
     Base.raise (Compile_error (add_hints unavailable e)));
  ConstEval.evaluate_constant_expressions ctx all_decls;
  VariableAlloc.allocate_variables ctx all_decls;
  if sel.rebuild_globals then (
    Ain.clear_global_initvals base;
    GlobalInit.write_initvals ctx decls);
  (* Generate the code. *)
  let base_crcs =
    Array.init base_info.sizes.nr_functions ~f:(fun i ->
        (Ain.get_function_by_index base i).crc)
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
  compile_block "" initializers;
  if keep_crc then
    Array.iteri base_crcs ~f:(fun i crc ->
        let f = Ain.get_function_by_index base i in
        if not (Int32.equal f.crc crc) then
          Ain.write_function base { f with crc })
