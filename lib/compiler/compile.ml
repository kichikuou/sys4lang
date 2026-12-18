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

type source =
  | Jaf of string * declaration list
  | Hll of string * string * declaration list
  (* A template instance: its declarations and the initializers of its
     classes. *)
  | Instance of declaration list
  (* The global initializer, the initializers of the classes, the functions of
     the enums, and NULL. *)
  | Generated of declaration list

type program = source list

(* The declarations of a source, an instance, or the generated functions. *)
let declarations = function
  | Jaf (_, decls) | Instance decls | Generated decls -> decls
  | Hll _ -> []

let parse_file ctx parser file read_file =
  let source = read_file file in
  let lexbuf = Lexing.from_string source in
  Lexing.set_filename lexbuf file;
  try parser (Lexer.token ~version:ctx.version) lexbuf with
  | Lexer.Error | Parser.Error -> CompileError.syntax_error lexbuf
  | e -> raise e

(* pass 1: Parse jaf/hll files and register the declarations *)
let parse_pass ctx sources read_file =
  List.map sources ~f:(function
    | Pje.Jaf f ->
        let jaf = parse_file ctx Parser.jaf f read_file in
        Jaf (f, Declarations.register ctx jaf)
    | Pje.Hll (f, import_name) ->
        let hll = parse_file ctx Parser.hll f read_file in
        let hll_name = Stdlib.Filename.(chop_extension (basename f)) in
        Hll (hll_name, import_name, hll)
    | _ -> failwith "unreachable")

(* Registers, resolves, and lays out the initializers of [decls], and returns
   them. *)
let generate_initializers ctx decls =
  let initializers =
    List.map (Initializers.generate ctx decls) ~f:(fun f -> Function f)
  in
  let initializers = Declarations.register ctx initializers in
  Declarations.resolve ctx initializers;
  Layout.layout ctx initializers;
  initializers

(* Prepares the resolved declarations for type analysis: defines the classes,
   gives bodies to the auto-implemented accessors, and writes the AIN
   tables. *)
let define_declarations ctx decls =
  Declarations.define_classes ctx decls;
  AutoAccessor.generate decls;
  Layout.layout ctx decls

(* Puts the initializers of the classes of each instance in [instances] in the
   instance. Returns the instances and the other initializers. *)
let with_initializers instances initializers =
  let owners = Hashtbl.create (module String) in
  List.iteri instances ~f:(fun i decls ->
      List.iter decls ~f:(function
        | StructDef s -> Hashtbl.set owners ~key:s.name ~data:i
        | _ -> ()));
  let owner = function
    | Function { class_name = Some c; _ } -> Hashtbl.find owners c
    | _ -> None
  in
  let instances =
    List.mapi instances ~f:(fun i decls ->
        Instance
          (decls
          @ List.filter initializers ~f:(fun f ->
              Option.equal Int.equal (owner f) (Some i))))
  in
  (instances, List.filter initializers ~f:(fun f -> Option.is_none (owner f)))

(* pass 2: Resolve type specifiers, and write the AIN tables *)
let layout_pass ctx program =
  let libraries =
    List.filter_map program ~f:(function
      | Jaf (_, jaf) ->
          Declarations.resolve ctx jaf;
          None
      | Hll (hll_name, import_name, hll) ->
          Declarations.resolve_hll ctx hll;
          Some
            (Declarations.register_library ctx hll ~hll_name ~import_name, hll)
      | Instance _ | Generated _ -> None)
  in
  let instances = Declarations.take_instances ctx in
  let decls = List.concat_map program ~f:declarations @ List.concat instances in
  define_declarations ctx decls;
  List.iter libraries ~f:(fun (lib, hll) -> Layout.add_library ctx lib hll);
  let instances, initializers =
    with_initializers instances (generate_initializers ctx decls)
  in
  (* The global initializer has the last index, and its code comes first. *)
  let global, classes =
    List.partition_tf initializers ~f:(function
      | Function { class_name = None; _ } -> true
      | _ -> false)
  in
  (* The code of the functions of the enums follows the initializers. *)
  let is_enum = function Enum _ -> true | _ -> false in
  let enums = List.filter decls ~f:is_enum in
  let program =
    List.map program ~f:(function
      | Jaf (name, jaf) -> Jaf (name, List.filter jaf ~f:(Fn.non is_enum))
      | source -> source)
  in
  let null = Function (Initializers.null_function ()) in
  program @ instances @ [ Generated (global @ classes @ enums @ [ null ]) ]

(* pass 3: Type analysis. The analysis makes the instances of function
   templates and method templates, and their bodies can make more instances.
   The instances are prepared and analyzed until no new instance is made.
   Returns the program with the instances. The errors of all sources are
   reported together. *)
let type_check_pass ctx program =
  let errors =
    List.concat_map program ~f:(fun source ->
        TypeAnalysis.check_types ctx (declarations source))
  in
  let rec check_instances errors acc =
    match Declarations.take_instances ctx with
    | [] -> (errors, List.rev acc)
    | instances ->
        let decls = List.concat instances in
        define_declarations ctx decls;
        let instances, others =
          with_initializers instances (generate_initializers ctx decls)
        in
        if not (List.is_empty others) then
          CompileError.compiler_bug "initializer outside of the instances" None;
        let errors =
          List.fold instances ~init:errors ~f:(fun errors instance ->
              errors @ TypeAnalysis.check_types ctx (declarations instance))
        in
        check_instances errors (List.rev_append instances acc)
  in
  let errors, instances = check_instances errors [] in
  if not (List.is_empty errors) then CompileError.raise_list errors;
  program @ instances

(* pass 4: Constant evaluation and variable allocation. Constant evaluation
   reads expressions of other files, so it runs after the type analysis of
   all files. *)
let allocation_pass ctx program =
  let allocate_variables = VariableAlloc.allocator ctx in
  List.iter program ~f:(fun source ->
      let decls = declarations source in
      ConstEval.evaluate_constant_expressions ctx decls;
      GlobalInit.write_initvals ctx decls;
      allocate_variables decls)

(* pass 5: Code generation *)
(* Emits the code of the declarations of a source file with the code
   generator of the AIN version. *)
let generate_code ?eof ctx decls debug_info =
  if ctx.version >= 1100 then CodegenV11.compile ?eof ctx decls debug_info
  else Codegen.compile ?eof ctx decls debug_info

(* The order of the code and the EOF instructions. Returns the declarations
   of each file in the order of their code, with their EOF instruction.

   Up to AIN v11, the code is in the order of the sources, and each file ends
   with EOF that has the index of its name in the file name table.

   In AIN v12, there is no file name table. Sources and template instances
   with code each end with EOF numbered sequentially from 0, followed by the
   generated functions without EOF. Files without code and delegate template
   instances have no EOF. *)
let arrange ctx program : (declaration list * CodeWriter.eof) list =
  if ctx.version < 1200 then
    List.filter_map program ~f:(function
      | Jaf (name, decls) ->
          let name = String.tr ~target:'/' ~replacement:'\\' name in
          Some (decls, fun ~has_code:_ -> Some (Ain.add_file ctx.ain name))
      | Generated decls ->
          Some (decls, fun ~has_code:_ -> Some (Ain.add_file ctx.ain ""))
      | Instance decls ->
          CompileError.compiler_bug "template instance before AIN v12"
            (Option.map (List.hd decls) ~f:(fun d -> ASTDeclaration d))
      | Hll _ -> None)
  else
    let next_eof = ref 0 in
    let eof ~has_code =
      if has_code then (
        let n = !next_eof in
        Int.incr next_eof;
        Some n)
      else None
    in
    let files =
      List.filter_map program ~f:(function
        | Jaf (_, decls) -> Some (decls, eof)
        | Instance [ DelegateDef _ ] -> None
        | Instance decls -> Some (decls, eof)
        | Hll _ | Generated _ -> None)
    in
    let generated =
      List.concat_map program ~f:(function Generated decls -> decls | _ -> [])
    in
    files @ [ (generated, fun ~has_code:_ -> None) ]

let codegen_pass ctx program debug_info =
  List.iter (arrange ctx program) ~f:(fun (decls, eof) ->
      (* TODO: disable in release builds *)
      SanityCheck.check_invariants ctx decls;
      generate_code ~eof ctx decls debug_info)

let compile ctx sources debug_info read_file =
  let program = parse_pass ctx sources read_file in
  let program = layout_pass ctx program in
  let program = type_check_pass ctx program in
  allocation_pass ctx program;
  codegen_pass ctx program debug_info
