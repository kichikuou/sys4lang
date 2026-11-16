(* Copyright (C) 2025 kichikuou <KichikuouChrome@gmail.com>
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
open Document
module Lsp = Linol_lsp.Lsp

type t = {
  read_file : string -> string;
  mutable ctx : Jaf.context;
  mutable pje : Pje.t;
  documents : (string, Document.t) Hashtbl.t;
}

let backslash_to_slash = String.map ~f:(function '\\' -> '/' | c -> c)

let find_document proj path =
  Hashtbl.find proj.documents (backslash_to_slash path)

let set_document proj path doc =
  Hashtbl.set proj.documents ~key:(backslash_to_slash path) ~data:doc

let predefined_constants =
  Jaf.
    [
      {
        name = "true";
        location = dummy_location;
        array_dim = [];
        is_const = true;
        name2 = None;
        is_interface_decl = false;
        is_private = false;
        kind = GlobalVar;
        type_spec = { ty = Bool; location = dummy_location };
        initval = None;
        index = None;
      };
      {
        name = "false";
        location = dummy_location;
        array_dim = [];
        is_const = true;
        name2 = None;
        is_interface_decl = false;
        is_private = false;
        kind = GlobalVar;
        type_spec = { ty = Bool; location = dummy_location };
        initval = None;
        index = None;
      };
    ]

let create ~read_file =
  {
    read_file;
    ctx = Jaf.create_context ~constants:predefined_constants (Ain.create 4 0);
    pje = Pje.default_pje "default.pje" SJIS;
    documents = Hashtbl.create (module String);
  }

let initialize proj pje_path =
  proj.pje <- PjeLoader.load proj.read_file pje_path;
  proj.ctx <-
    Jaf.create_context ~constants:predefined_constants (Pje.create_ain proj.pje);
  let open Stdlib.Filename in
  if String.equal proj.pje.source_dir "." then
    proj.pje.source_dir <- dirname pje_path
  else if is_relative proj.pje.source_dir then
    proj.pje.source_dir <- concat (dirname pje_path) proj.pje.source_dir

let resolve_source_path proj fname =
  Stdlib.Filename.concat proj.pje.source_dir fname

(* The import name of the .hll file [path] in the project. *)
let hll_import_name proj path =
  List.find_map (Pje.collect_sources proj.pje) ~f:(function
    | Hll (fname, import_name)
      when String.equal
             (backslash_to_slash (resolve_source_path proj fname))
             (backslash_to_slash path) ->
        Some import_name
    | _ -> None)

let update_document proj ~path contents =
  let previous = find_document proj path in
  let hll_import_name =
    match previous with
    | Some doc -> doc.import_name
    | None -> hll_import_name proj path
  in
  let doc =
    match hll_import_name with
    | Some _ ->
        Document.create proj.ctx ~fname:path ?hll_import_name ?previous contents
    | None ->
        Document.create proj.ctx ~fname:path ?previous
          ~predefined:predefined_constants contents
  in
  set_document proj path doc;
  List.map doc.errors ~f:(fun (range, message) ->
      Lsp.Types.Diagnostic.create ~range ~message:(`String message) ())

let initial_scan proj =
  let to_utf8 =
    match proj.pje.encoding with UTF8 -> Fn.id | SJIS -> Sjis.to_utf8
  in
  List.map (Pje.collect_sources proj.pje) ~f:(fun source ->
      match source with
      | Jaf fname ->
          let path = resolve_source_path proj fname in
          Document.parse proj.ctx ~fname:path ~predefined:predefined_constants
            (proj.read_file path |> to_utf8)
      | Hll (fname, hll_import_name) ->
          let path = resolve_source_path proj fname in
          Document.parse proj.ctx ~fname:path ~hll_import_name
            (proj.read_file path |> to_utf8)
      | Include _ -> failwith "unexpected include")
  |> fun docs ->
  List.iter docs ~f:(fun doc ->
      Document.resolve ~decl_only:true doc;
      set_document proj doc.path doc);
  (* The interfaces of a class are defined after the types of all files are
     resolved. The errors of the files that are not open are not reported. *)
  List.iter docs ~f:Document.define

let rec jaf_base_type = function
  | Jaf.Ref t | Jaf.Array t | Jaf.VarRef t | Jaf.Option t -> jaf_base_type t
  | t -> t

(* The declaration of the type [ty] for hover: its kind and its name. *)
let type_description proj ty =
  match jaf_base_type ty with
  | Struct (name, _) when Hashtbl.mem proj.ctx.structs name ->
      Some ("class " ^ name)
  | IFace (name, _) when Hashtbl.mem proj.ctx.structs name ->
      Some ("interface " ^ name)
  | EnumType (name, _) when Hashtbl.mem proj.ctx.enums name ->
      Some ("enum " ^ name)
  | FuncType (Some (name, _)) when Hashtbl.mem proj.ctx.functypes name ->
      Some ("functype " ^ name)
  | Delegate (Some (name, _)) when Hashtbl.mem proj.ctx.delegates name ->
      Some ("delegate " ^ name)
  | _ -> None

(* The location of the declaration of the type [ty]. *)
let type_location proj ty =
  match jaf_base_type ty with
  | Struct (name, _) | IFace (name, _) ->
      Option.map (Hashtbl.find proj.ctx.structs name) ~f:(fun s -> s.loc)
  | EnumType (name, _) ->
      Option.map (Hashtbl.find proj.ctx.enums name) ~f:(fun e -> e.loc)
  | FuncType (Some (name, _)) ->
      Option.map (Hashtbl.find proj.ctx.functypes name) ~f:(fun f -> f.loc)
  | Delegate (Some (name, _)) ->
      Option.map (Hashtbl.find proj.ctx.delegates name) ~f:(fun f -> f.loc)
  | _ -> None

(* The name of the class or the interface of a member access on a value of
   type [ty]. *)
let class_of_type ty =
  match jaf_base_type ty with
  | Struct (name, _) | IFace (name, _) -> Some name
  | _ -> None

(* The function that the expression at the head of [nodes] calls, if the
   expression is the callee of a call. The call selects the overload. *)
let called_function = function
  | Jaf.ASTExpression e
    :: Jaf.ASTExpression
         {
           node =
             Call
               ( callee,
                 _,
                 ( FunctionCall f
                 | MethodCall f
                 | ConstructorCall f
                 | HLLCall (_, f) ) );
           _;
         }
    :: _
    when phys_equal callee e ->
      Some f
  | _ -> None

(* The function that [name] names: the overload that a call selects, or the
   first overload. *)
let named_function proj nodes name =
  match called_function nodes with
  | Some f -> Some f
  | None -> Jaf.find_function proj.ctx name

let function_hover (f : Jaf.fundecl) =
  Jaf.decl_to_string (Function { f with body = None })

let enum_value_hover (e : Jaf.jaf_enum) value =
  match List.Assoc.find e.values value ~equal:String.equal with
  | Some n -> Printf.sprintf "%s::%s = %d" e.name value n
  | None -> e.name ^ "::" ^ value

let get_hover proj ~path pos =
  match find_document proj path with
  | None -> None
  | Some doc -> (
      let make_hover location content =
        Some
          (Lsp.Types.Hover.create
             ~contents:
               (`MarkupContent
                  (Lsp.Types.MarkupContent.create ~kind:PlainText ~value:content))
             ~range:(to_lsp_range doc.lexbuf.lex_buffer location)
             ())
      in
      let nodes = get_nodes_for_pos doc pos in
      match nodes with
      | Jaf.ASTExpression { node = Ident (_, EnumValue (e, value)); loc; _ }
        :: _ ->
          make_hover loc (enum_value_hover e value)
      | Jaf.ASTExpression { node = Member (_, _, SystemFunction sys); loc; _ }
        :: _ ->
          let f = Builtin.fundecl_of_syscall sys in
          make_hover loc (Jaf.decl_to_string (Function f))
      | Jaf.ASTExpression
          { node = Member (_, _, HLLFunction (lib, fun_name)); loc; _ }
        :: _
      | Jaf.ASTExpression
          { node = Member (_, fun_name, BuiltinHLL lib); loc; _ }
        :: _ ->
          let f =
            Option.first_some (called_function nodes)
              (Jaf.find_hll_function lib fun_name)
          in
          Option.bind f ~f:(fun f -> make_hover loc (function_hover f))
      | (Jaf.ASTExpression
           { node = Member (obj, _, BuiltinMethod builtin); loc; _ } as ast_node)
        :: _ ->
          let f =
            Builtin.fundecl_of_builtin proj.ctx builtin obj.ty (Some ast_node)
          in
          make_hover loc (Jaf.decl_to_string (Function f))
      | Jaf.ASTExpression { node = Member (_, _, ClassMethod f); loc; _ } :: _
        ->
          make_hover loc (function_hover f)
      | Jaf.ASTExpression { node = Member (_, name, EnumFunction f); loc; _ }
        :: _ ->
          (* The value of the enum is the first argument. *)
          make_hover loc
            (function_hover { f with name; params = List.drop f.params 1 })
      | Jaf.ASTExpression { node = Ident (_, FunctionName name); loc; _ } :: _
        ->
          Option.bind (named_function proj nodes name) ~f:(fun f ->
              make_hover loc (function_hover f))
      | Jaf.ASTExpression { ty; loc; _ } :: _ ->
          make_hover loc (Jaf.jaf_type_to_string ty)
      | Jaf.ASTType { ty; location } :: _ ->
          Option.bind (type_description proj ty) ~f:(make_hover location)
      | (Jaf.ASTStructDecl sdecl as decl) :: _ ->
          make_hover (Jaf.ast_node_pos decl) (Jaf.sdecl_to_string sdecl)
      | _ -> None)

(* The location of the definition of [f], or of its declaration if it has no
   definition. *)
let location_of_function proj (f : Jaf.fundecl) =
  match Jaf.function_entry_of proj.ctx f with
  | Some { def = Some d; _ } -> d.loc
  | Some { decl = Some d; _ } -> d.loc
  | _ -> f.loc

let location_of_func proj name =
  Option.map (Jaf.find_function proj.ctx name) ~f:(location_of_function proj)

let find_location proj path pos f =
  match find_document proj path with
  | None -> None
  | Some doc -> (
      match f doc (get_nodes_for_pos doc pos) with
      | Some loc -> (
          let fname = (fst loc).Lexing.pos_fname in
          match find_document proj fname with
          | None -> None
          | Some doc ->
              let range = to_lsp_range doc.lexbuf.lex_buffer loc in
              let uri = Lsp.Types.DocumentUri.of_path fname in
              Some (`Location [ Lsp.Types.Location.create ~uri ~range ]))
      | None -> None)

let get_definition proj ~path pos =
  find_location proj path pos (fun doc nodes ->
      match nodes with
      | Jaf.ASTExpression
          {
            node =
              Ident
                ( _,
                  ( LocalVariable v
                  | CapturedVariable (_, v)
                  | GlobalVariable v
                  | GlobalConstant v ) );
            _;
          }
        :: _
      | Jaf.ASTExpression
          { node = Member (_, _, (ClassVariable v | ClassConst v)); _ }
        :: _
      | Jaf.ASTExpression { node = CondDecl v; _ } :: _ ->
          Some v.location
      | Jaf.ASTExpression { node = Ident (_, EnumValue (e, _)); _ } :: _ ->
          Some e.loc
      | Jaf.ASTExpression { node = Ident (_, FunctionName name); _ } :: _ ->
          Option.map
            (named_function proj nodes name)
            ~f:(location_of_function proj)
      | Jaf.ASTExpression
          { node = Member (_, _, (ClassMethod f | EnumFunction f)); _ }
        :: _
      | Jaf.ASTExpression { node = FuncAddr (_, Some f); _ } :: _ ->
          Some (location_of_function proj f)
      | Jaf.ASTExpression { node = Member (_, _, ClassProperty p); _ } :: _ ->
          Some p.loc
      | Jaf.ASTExpression
          {
            node = Member (_, fun_name, (HLLFunction (lib, _) | BuiltinHLL lib));
            _;
          }
        :: _ ->
          Option.first_some (called_function nodes)
            (Jaf.find_hll_function lib fun_name)
          |> Option.map ~f:(fun (f : Jaf.fundecl) -> f.loc)
      | Jaf.ASTExpression { node = Cast (ty, _); _ } :: _ ->
          type_location proj ty
      | Jaf.ASTType { ty; _ } :: _ -> type_location proj ty
      | Jaf.ASTStructDecl (Method d | Constructor d | Destructor d) :: _ ->
          Some (location_of_function proj d)
      | Jaf.ASTStructDecl (Property p) :: _ ->
          List.find p.accessors ~f:(fun a ->
              range_contains doc.lexbuf.lex_buffer a.func.loc pos)
          |> Option.map ~f:(fun (a : Jaf.accessor) ->
              location_of_function proj a.func)
      | _ -> None)

let get_type_definition proj ~path pos =
  find_location proj path pos (fun _ -> function
    | Jaf.ASTExpression { ty; _ } :: _ -> type_location proj ty
    | _ -> None)

(* ---- Find references ---- *)

type ref_symbol =
  | RefGlobal of string
  | RefFunction of string
  | RefStructMember of string * string
  | RefProperty of string * string
  | RefStruct of string
  | RefFuncType of string
  | RefDelegate of string
  | RefEnum of string
  | RefEnumValue of string * string
  | RefLocalVar of Jaf.location

let loc_equal (a : Jaf.location) (b : Jaf.location) = Poly.equal a b

let type_symbol ty =
  match jaf_base_type ty with
  | Struct (name, _) | IFace (name, _) -> Some (RefStruct name)
  | FuncType (Some (name, _)) -> Some (RefFuncType name)
  | Delegate (Some (name, _)) -> Some (RefDelegate name)
  | EnumType (name, _) -> Some (RefEnum name)
  | _ -> None

let symbol_at_nodes nodes =
  let rec enclosing_struct = function
    | Jaf.ASTDeclaration (Jaf.StructDef { name; _ }) :: _
    | Jaf.ASTDeclaration (Jaf.InterfaceDef { name; _ }) :: _ ->
        Some name
    | _ :: rest -> enclosing_struct rest
    | [] -> None
  in
  match nodes with
  | Jaf.ASTExpression
      { node = Ident (_, (LocalVariable v | CapturedVariable (_, v))); _ }
    :: _ ->
      Some (RefLocalVar v.location)
  | Jaf.ASTExpression
      { node = Ident (name, (GlobalVariable _ | GlobalConstant _)); _ }
    :: _ ->
      Some (RefGlobal name)
  | Jaf.ASTExpression { node = Ident (_, EnumValue (e, value)); _ } :: _ ->
      Some (RefEnumValue (e.name, value))
  | Jaf.ASTExpression { node = Ident (_, FunctionName name); _ } :: _
  | Jaf.ASTExpression { node = FuncAddr (name, _); _ } :: _ ->
      Some (RefFunction name)
  | Jaf.ASTExpression
      { node = Member (_, _, (ClassMethod f | EnumFunction f)); _ }
    :: _ ->
      Some (RefFunction (Jaf.mangled_name f))
  | Jaf.ASTExpression
      { node = Member (obj, m_name, (ClassVariable _ | ClassConst _)); _ }
    :: _ ->
      Option.map (class_of_type obj.ty) ~f:(fun s_name ->
          RefStructMember (s_name, m_name))
  | Jaf.ASTExpression { node = Member (obj, name, ClassProperty _); _ } :: _ ->
      Option.map (class_of_type obj.ty) ~f:(fun s_name ->
          RefProperty (s_name, name))
  | Jaf.ASTExpression { node = MemberAddr (s_name, v); _ } :: _ ->
      Some (RefStructMember (s_name, v.name))
  | Jaf.ASTExpression { node = Cast (ty, _); _ } :: _
  | Jaf.ASTType { ty; _ } :: _ ->
      type_symbol ty
  | Jaf.ASTStructDecl (Method d | Constructor d | Destructor d) :: _ ->
      Some (RefFunction (Jaf.mangled_name d))
  | Jaf.ASTStructDecl (Property p) :: rest ->
      Option.map (enclosing_struct rest) ~f:(fun s_name ->
          RefProperty (s_name, p.name))
  | Jaf.ASTDeclaration (Function d) :: _ ->
      Some (RefFunction (Jaf.mangled_name d))
  | Jaf.ASTDeclaration (StructDef { name; _ }) :: _
  | Jaf.ASTDeclaration (InterfaceDef { name; _ }) :: _ ->
      Some (RefStruct name)
  | Jaf.ASTDeclaration (FuncTypeDef f) :: _ -> Some (RefFuncType f.name)
  | Jaf.ASTDeclaration (DelegateDef f) :: _ -> Some (RefDelegate f.name)
  | Jaf.ASTDeclaration (Enum { name = Some name; _ }) :: _ ->
      Some (RefEnum name)
  | Jaf.ASTVariable v :: rest -> (
      match v.kind with
      | GlobalVar -> Some (RefGlobal v.name)
      | LocalVar | Parameter -> Some (RefLocalVar v.location)
      | ClassVar -> (
          match enclosing_struct rest with
          | Some s_name -> Some (RefStructMember (s_name, v.name))
          | None -> None))
  | _ -> None

(* Walks a subtree (fundecl or toplevel) and collects locations of
   expressions/types/declarations matching [target]. Declaration-site
   matches are emitted only when [include_declaration] is true. *)
class reference_collector target ~include_declaration =
  object (self)
    inherit Jaf.ivisitor as super
    val mutable refs : Jaf.location list = []
    method refs = refs
    method private add loc = refs <- loc :: refs

    method private add_type_reference ty loc =
      if Option.exists (type_symbol ty) ~f:(Poly.equal target) then self#add loc

    method! visit_expression expr =
      (match (expr.node, target) with
      | Ident (_, (LocalVariable v | CapturedVariable (_, v))), RefLocalVar tgt
        when loc_equal v.location tgt ->
          self#add expr.loc
      | Ident (name, (GlobalVariable _ | GlobalConstant _)), RefGlobal tgt
        when String.equal name tgt ->
          self#add expr.loc
      | Ident (_, EnumValue (e, v)), RefEnumValue (te, tv)
        when String.equal e.name te && String.equal v tv ->
          self#add expr.loc
      | Ident (_, FunctionName name), RefFunction tgt when String.equal name tgt
        ->
          self#add expr.loc
      | Member (_, _, (ClassMethod f | EnumFunction f)), RefFunction tgt
        when String.equal (Jaf.mangled_name f) tgt ->
          self#add expr.loc
      | FuncAddr (name, _), RefFunction tgt when String.equal name tgt ->
          self#add expr.loc
      | ( Member (obj, m, (ClassVariable _ | ClassConst _)),
          RefStructMember (ts, tm) )
        when Option.exists (class_of_type obj.ty) ~f:(String.equal ts)
             && String.equal m tm ->
          self#add expr.loc
      | Member (obj, m, ClassProperty _), RefProperty (ts, tm)
        when Option.exists (class_of_type obj.ty) ~f:(String.equal ts)
             && String.equal m tm ->
          self#add expr.loc
      | MemberAddr (s, v), RefStructMember (ts, tm)
        when String.equal s ts && String.equal v.name tm ->
          self#add expr.loc
      | Cast (ty, _), _ -> self#add_type_reference ty expr.loc
      | _ -> ());
      super#visit_expression expr

    method! visit_type_specifier ts =
      self#add_type_reference ts.ty ts.location;
      super#visit_type_specifier ts

    method! visit_variable v =
      (if include_declaration then
         match (v.kind, target) with
         | GlobalVar, RefGlobal tgt when String.equal v.name tgt ->
             self#add v.location
         | (LocalVar | Parameter), RefLocalVar tgt when loc_equal v.location tgt
           ->
             self#add v.location
         | ClassVar, RefStructMember (ts, tm) when String.equal v.name tm -> (
             match self#current_struct_name with
             | Some s when String.equal s ts -> self#add v.location
             | _ -> ())
         | _ -> ());
      super#visit_variable v

    method! visit_property p =
      (if include_declaration then
         match (target, self#current_struct_name) with
         | RefProperty (ts, tm), Some s
           when String.equal s ts && String.equal p.name tm ->
             self#add p.loc
         | _ -> ());
      super#visit_property p

    method! visit_fundecl f =
      (if include_declaration then
         match target with
         | RefFunction tgt when String.equal (Jaf.mangled_name f) tgt ->
             self#add f.loc
         | _ -> ());
      super#visit_fundecl f

    method! visit_declaration d =
      (if include_declaration then
         match (d, target) with
         | StructDef { name; loc; _ }, RefStruct tgt
         | InterfaceDef { name; loc; _ }, RefStruct tgt
         | Enum { name = Some name; loc; _ }, RefEnum tgt
           when String.equal name tgt ->
             self#add loc
         | FuncTypeDef f, RefFuncType tgt when String.equal f.name tgt ->
             self#add f.loc
         | DelegateDef f, RefDelegate tgt when String.equal f.name tgt ->
             self#add f.loc
         | _ -> ());
      super#visit_declaration d
  end

let ensure_fully_resolved proj =
  Hashtbl.iter proj.documents ~f:(fun doc ->
      if not doc.fully_resolved then (
        let saved_errors = doc.errors in
        Document.resolve doc;
        (* Errors from type analysis on files the user hasn't opened should
           not leak into diagnostics. *)
        doc.errors <- saved_errors;
        doc.fully_resolved <- true))

let location_to_lsp proj (loc : Jaf.location) =
  let fname = (fst loc).Lexing.pos_fname in
  match find_document proj fname with
  | None -> None
  | Some doc ->
      let range = to_lsp_range doc.lexbuf.lex_buffer loc in
      let uri = Lsp.Types.DocumentUri.of_path fname in
      Some (Lsp.Types.Location.create ~uri ~range)

(* Find the innermost enclosing fundecl from a node stack returned by
   [get_nodes_for_pos] (innermost-first). *)
let rec enclosing_fundecl_of_nodes = function
  | Jaf.ASTDeclaration (Jaf.Function f) :: _ -> Some f
  | Jaf.ASTStructDecl (Method f | Constructor f | Destructor f) :: _ -> Some f
  | _ :: rest -> enclosing_fundecl_of_nodes rest
  | [] -> None

let get_references proj ~path pos ~include_declaration =
  match find_document proj path with
  | None -> None
  | Some doc ->
      let nodes = get_nodes_for_pos doc pos in
      Option.map (symbol_at_nodes nodes) ~f:(fun target ->
          let locs =
            match target with
            | RefLocalVar _ ->
                let v = new reference_collector target ~include_declaration in
                Option.iter
                  (enclosing_fundecl_of_nodes nodes)
                  ~f:v#visit_fundecl;
                v#refs
            | _ ->
                ensure_fully_resolved proj;
                Hashtbl.fold proj.documents ~init:[]
                  ~f:(fun ~key:_ ~data:doc acc ->
                    let v =
                      new reference_collector target ~include_declaration
                    in
                    v#visit_toplevel doc.toplevel;
                    List.rev_append v#refs acc)
          in
          (* The type specifier of a declaration of variables is also the
             type specifier of its variables. *)
          List.dedup_and_sort locs ~compare:Poly.compare
          |> List.filter_map ~f:(location_to_lsp proj))

let get_completion proj ~path pos =
  let text, scope =
    match find_document proj path with
    | None -> (Stdlib.Bytes.empty, None)
    | Some doc ->
        ( doc.lexbuf.lex_buffer,
          Some (doc.last_good_toplevel, doc.last_good_lexbuf.lex_buffer) )
  in
  Completion.get_completion proj.ctx ~text ~scope pos

let get_signature_help proj ~path pos =
  match find_document proj path with
  | None -> None
  | Some doc ->
      let text = doc.lexbuf.lex_buffer in
      let scope =
        Some (doc.last_good_toplevel, doc.last_good_lexbuf.lex_buffer)
      in
      Completion.get_signature_help proj.ctx ~text ~scope pos

let get_entrypoint proj =
  match location_of_func proj "main" with
  | Some loc -> (
      let fname = (fst loc).Lexing.pos_fname in
      match find_document proj fname with
      | None -> None
      | Some doc ->
          let range = to_lsp_range doc.lexbuf.lex_buffer loc in
          let uri = Lsp.Types.DocumentUri.of_path fname in
          Some (Lsp.Types.Location.create ~uri ~range))
  | None -> None
