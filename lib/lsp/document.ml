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
module Lsp = Linol_lsp.Lsp

(* LSP expects character offsets based on utf-16 representation. *)
let count_utf16_code_units_of_utf8_bytes bytes start end_ =
  let rec loop i n =
    if i >= end_ then n
    else
      let ch = Bytes.get bytes i in
      if Char.O.(ch <= '\x7f') then loop (i + 1) (n + 1)
      else if Char.O.(ch <= '\xbf') then failwith "invalid utf-8 sequence"
      else if Char.O.(ch <= '\xdf') then loop (i + 2) (n + 1)
      else if Char.O.(ch <= '\xef') then loop (i + 3) (n + 1)
      else if Char.O.(ch <= '\xf7') then loop (i + 4) (n + 2)
      else failwith "invalid utf-8 sequence"
  in
  loop start 0

let to_lsp_position (text : bytes) (p : Lexing.position) =
  try
    Lsp.Types.Position.create ~line:(p.pos_lnum - 1)
      ~character:
        (count_utf16_code_units_of_utf8_bytes text p.pos_bol p.pos_cnum)
  with _ ->
    Printf.failwithf "to_lsp_position failed: %s %d %d %d" p.pos_fname
      p.pos_lnum p.pos_bol p.pos_cnum ()

let to_lsp_range text (start, end_) =
  Lsp.Types.Range.create
    ~start:(to_lsp_position text start)
    ~end_:(to_lsp_position text end_)

let range_contains text range (pos : Lsp.Types.Position.t) =
  let Lsp.Types.Range.{ start; end_ } = to_lsp_range text range in
  (start.line < pos.line
  || (start.line = pos.line && start.character <= pos.character))
  && (end_.line > pos.line
     || (end_.line = pos.line && end_.character >= pos.character))

type t = {
  ctx : Jaf.context;
  path : string;
  import_name : string option;
  lexbuf : Lexing.lexbuf;
  toplevel : Jaf.declaration list;
  registered : Jaf.declaration list;
  last_good_toplevel : Jaf.declaration list;
  last_good_lexbuf : Lexing.lexbuf;
  mutable last_good_library : Jaf.library option;
  mutable errors : (Lsp.Types.Range.t * string) list;
  mutable fully_resolved : bool;
}

external reraise : exn -> 'a = "%reraise"

(* The diagnostics of [exn] in the text of [lexbuf]. An error in another file
   is at the start of the text, with the name of the file. *)
let make_errors (lexbuf : Lexing.lexbuf) exn =
  let origin = Lsp.Types.Position.create ~line:0 ~character:0 in
  let at_origin message =
    (Lsp.Types.Range.create ~start:origin ~end_:origin, message)
  in
  let make ((start, _) as loc) message =
    if String.equal start.Lexing.pos_fname lexbuf.lex_curr_p.pos_fname then
      (to_lsp_range lexbuf.lex_buffer loc, message)
    else if String.is_empty start.pos_fname then at_origin message
    else
      at_origin
        (Printf.sprintf "%s:%d: %s"
           (Stdlib.Filename.basename start.pos_fname)
           start.pos_lnum message)
  in
  let rec of_error : CompileError.compile_error -> _ = function
    | Error (msg, loc) -> [ make loc msg ]
    | Message msg -> [ at_origin msg ]
    | ErrorList errors -> List.concat_map errors ~f:of_error
  in
  match exn with
  | Lexer.Error | Parser.Error ->
      [ make (lexbuf.lex_start_p, lexbuf.lex_curr_p) "Syntax error." ]
  | CompileError.Compile_error e -> of_error e
  | e -> reraise e

let has_syntax_error doc = not (phys_equal doc.lexbuf doc.last_good_lexbuf)

(* Removes from the context what [doc] has put there. *)
let unregister doc =
  Declarations.unregister doc.ctx doc.last_good_toplevel;
  Option.iter doc.last_good_library ~f:(fun lib ->
      Declarations.unregister_library doc.ctx
        ~import_name:(Option.value_exn doc.import_name)
        lib);
  doc.last_good_library <- None

(* A global declaration replaces the predefined constant of the same name. The
   constant comes back when the declaration is unregistered. *)
let hide_predefined (ctx : Jaf.context) predefined decls =
  List.iter predefined ~f:(fun (v : Jaf.variable) ->
      Hashtbl.add ctx.globals ~key:v.name ~data:v |> ignore);
  let hide (ds : Jaf.vardecls) =
    List.iter ds.vars ~f:(fun g ->
        match Hashtbl.find ctx.globals g.name with
        | Some v when List.exists predefined ~f:(phys_equal v) ->
            Hashtbl.remove ctx.globals g.name
        | _ -> ())
  in
  List.iter decls ~f:(function
    | Jaf.Global ds -> hide ds
    | GlobalGroup gg -> List.iter gg.vardecls ~f:hide
    | _ -> ())

(* Runs [f] on each element of [l], and returns the elements for which [f]
   fails, and the errors. *)
let partition_errors lexbuf l ~f =
  let errors = Queue.create () in
  let failed =
    List.filter l ~f:(fun x ->
        try
          f x;
          false
        with e ->
          Queue.enqueue_all errors (make_errors lexbuf e);
          true)
  in
  (failed, Queue.to_list errors)

let is_template : Jaf.declaration -> bool = function
  | StructDef s -> not (List.is_empty s.type_params)
  | Function f | DelegateDef f -> Declarations.is_template_function f
  | _ -> false

let parse (ctx : Jaf.context) ~fname ?hll_import_name ?previous
    ?(predefined = []) text =
  let lexbuf = Lexing.from_string text in
  Lexing.set_filename lexbuf fname;
  let parser =
    if Option.is_none hll_import_name then Parser.jaf else Parser.hll
  in
  match parser (Lexer.token ~version:ctx.version) lexbuf with
  | toplevel ->
      Option.iter previous ~f:unregister;
      hide_predefined ctx predefined toplevel;
      (* The templates are registered, and are not analyzed. A declaration
         that has an error stays in [toplevel], unless it is a template. *)
      let results =
        if Option.is_some hll_import_name then
          List.map toplevel ~f:(fun d -> Ok [ d ])
        else
          List.map toplevel ~f:(fun d ->
              match Declarations.register ctx [ d ] with
              | decls -> Ok decls
              | exception e -> Error (d, make_errors lexbuf e))
      in
      (* The instances of the templates that the text changes are made again
         from the new templates. *)
      let changed =
        Declarations.type_templates
          (toplevel
          @ Option.value_map previous ~default:[] ~f:(fun p ->
              p.last_good_toplevel))
      in
      let instance_errors =
        if List.is_empty changed then []
        else
          List.concat_map (Declarations.remake_instances ctx changed)
            ~f:(fun e -> make_errors lexbuf (CompileError.Compile_error e))
      in
      {
        ctx;
        path = fname;
        import_name = hll_import_name;
        lexbuf;
        toplevel =
          List.concat_map results ~f:(function
            | Ok decls -> decls
            | Error (d, _) -> if is_template d then [] else [ d ]);
        registered =
          List.concat_map results ~f:(function
            | Ok decls -> decls
            | Error _ -> []);
        last_good_toplevel = toplevel;
        last_good_lexbuf = lexbuf;
        last_good_library = None;
        errors =
          List.concat_map results ~f:(function
            | Ok _ -> []
            | Error (_, errors) -> errors)
          @ instance_errors;
        fully_resolved = false;
      }
  | exception e ->
      let last_good_toplevel, last_good_lexbuf, last_good_library =
        match previous with
        | Some prev ->
            ( prev.last_good_toplevel,
              prev.last_good_lexbuf,
              prev.last_good_library )
        | None -> ([], Lexing.from_string "", None)
      in
      {
        ctx;
        path = fname;
        import_name = hll_import_name;
        lexbuf;
        toplevel = [];
        registered = [];
        last_good_toplevel;
        last_good_lexbuf;
        last_good_library;
        errors = make_errors lexbuf e;
        fully_resolved = false;
      }

(* Defines the classes of [decls] and of the instances that are made since the
   last call, and returns the errors. *)
let define_classes ctx lexbuf decls =
  let define decls =
    snd
      (partition_errors lexbuf decls ~f:(fun d ->
           Declarations.define_classes ctx [ d ]))
  in
  let errors = define decls in
  errors @ define (List.concat (Declarations.take_instances ctx))

let define doc =
  if not (has_syntax_error doc) then
    ignore (define_classes doc.ctx doc.lexbuf doc.registered)

let resolve ?(decl_only = false) doc =
  if not (has_syntax_error doc) then (
    let add_errors errors = doc.errors <- doc.errors @ errors in
    (match doc.import_name with
    | None ->
        let failed, errors =
          partition_errors doc.lexbuf doc.toplevel ~f:(fun d ->
              Declarations.resolve doc.ctx [ d ])
        in
        add_errors errors;
        let resolved decls =
          List.filter decls ~f:(fun d ->
              not (List.mem failed d ~equal:phys_equal))
        in
        if not decl_only then (
          add_errors
            (define_classes doc.ctx doc.lexbuf (resolved doc.registered));
          add_errors
            (List.concat_map
               (TypeAnalysis.check_types doc.ctx (resolved doc.toplevel))
               ~f:(fun ce ->
                 make_errors doc.lexbuf (CompileError.Compile_error ce)));
          add_errors (define_classes doc.ctx doc.lexbuf []))
    | Some import_name -> (
        let hll_name = Stdlib.Filename.(chop_extension (basename doc.path)) in
        try
          Declarations.resolve_hll doc.ctx doc.toplevel;
          if Option.is_none doc.last_good_library then
            doc.last_good_library <-
              Some
                (Declarations.register_library doc.ctx doc.toplevel ~hll_name
                   ~import_name)
        with e -> add_errors (make_errors doc.lexbuf e)));
    if not decl_only then doc.fully_resolved <- true)

let create ctx ~fname ?hll_import_name ?(decl_only = false) ?previous
    ?predefined text =
  let doc = parse ctx ~fname ?hll_import_name ?previous ?predefined text in
  resolve ~decl_only doc;
  doc

class ast_locator (doc : t) (pos : Lsp.Types.Position.t) =
  (* The default argument values in a call are the expressions of the
     declaration, which can be in another file. *)
  let contains_pos (loc : Jaf.location) =
    String.equal (fst loc).pos_fname doc.path
    && range_contains doc.lexbuf.lex_buffer loc pos
  in
  object (self)
    inherit Jaf.ivisitor as super
    val mutable nodes : Jaf.ast_node list = []
    method nodes = nodes

    (* The body of a chain "root?.body" has [ChainRoot] in place of the root,
       at the location of the root, and the locations of the nodes of the
       body include the root. A position in the root is in the root only. *)
    method! visit_expression expr =
      if contains_pos expr.loc then
        match expr.node with
        | ChainRoot -> ()
        | NullCond (root, body) ->
            nodes <- ASTExpression expr :: nodes;
            if contains_pos root.loc then self#visit_expression root
            else self#visit_expression body
        | CondDecl v ->
            (* In "e is T x", the cast "e as T" and the type T precede the
               variable x. *)
            nodes <- ASTExpression expr :: nodes;
            Option.iter v.initval ~f:self#visit_expression;
            self#visit_type_specifier v.type_spec;
            self#visit_variable v
        | _ ->
            nodes <- ASTExpression expr :: nodes;
            super#visit_expression expr

    method! visit_statement stmt =
      if contains_pos stmt.loc then (
        nodes <- ASTStatement stmt :: nodes;
        super#visit_statement stmt)

    method! visit_declaration decl =
      let node = Jaf.ASTDeclaration decl in
      if contains_pos (Jaf.ast_node_pos node) then (
        nodes <- node :: nodes;
        super#visit_declaration decl)

    method! visit_struct_declaration decl =
      let node = Jaf.ASTStructDecl decl in
      if contains_pos (Jaf.ast_node_pos node) then (
        nodes <- node :: nodes;
        super#visit_struct_declaration decl)

    method! visit_variable var =
      let node = Jaf.ASTVariable var in
      if contains_pos (Jaf.ast_node_pos node) then (
        nodes <- node :: nodes;
        super#visit_variable var)

    method! visit_type_specifier t =
      let node = Jaf.ASTType t in
      if contains_pos (Jaf.ast_node_pos node) then (
        nodes <- node :: nodes;
        super#visit_type_specifier t)

    (* The backing field of a property, and the parameters and the return
       type of its accessors, are made by the parser at the locations of the
       property and of the accessors. They are not nodes of the source. *)
    method! visit_property p =
      self#visit_type_specifier p.type_spec;
      Option.iter p.backing_field ~f:(fun v ->
          Option.iter v.initval ~f:self#visit_expression);
      List.iter p.accessors ~f:(fun a ->
          Option.iter a.func.body ~f:(List.iter ~f:self#visit_statement))
  end

(* Returns the most specific node first. *)
let get_nodes_for_pos doc pos =
  let locator = new ast_locator doc pos in
  locator#visit_toplevel doc.toplevel;
  locator#nodes
