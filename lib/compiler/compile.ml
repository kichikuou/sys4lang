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

type program = source list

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
            (Declarations.register_library ctx hll ~hll_name ~import_name, hll))
  in
  let program =
    match Declarations.take_instances ctx with
    | [] -> program
    | instances -> program @ [ Jaf ("", instances) ]
  in
  let jafs =
    List.concat_map program ~f:(function Jaf (_, jaf) -> jaf | Hll _ -> [])
  in
  define_declarations ctx jafs;
  List.iter libraries ~f:(fun (lib, hll) -> Layout.add_library ctx lib hll);
  let initializers = generate_initializers ctx jafs in
  (* The global initializer has the last index, and its code comes first. *)
  let global, classes =
    List.partition_tf initializers ~f:(function
      | Function { class_name = None; _ } -> true
      | _ -> false)
  in
  (* The code of the functions of the enums follows the initializers. *)
  let is_enum = function Enum _ -> true | _ -> false in
  let enums = List.filter jafs ~f:is_enum in
  let program =
    List.map program ~f:(function
      | Jaf (name, jaf) -> Jaf (name, List.filter jaf ~f:(Fn.non is_enum))
      | hll -> hll)
  in
  let null = Function (Initializers.null_function ()) in
  program @ [ Jaf ("", global @ classes @ enums @ [ null ]) ]

(* pass 3: Type analysis. The analysis makes the instances of function
   templates and method templates, and their bodies can make more instances.
   The instances are prepared and analyzed until no new instance is made.
   Returns the program with the instances. The errors of all sources are
   reported together. *)
let type_check_pass ctx program =
  let errors =
    List.concat_map program ~f:(function
      | Jaf (_, jaf) -> TypeAnalysis.check_types ctx jaf
      | Hll _ -> [])
  in
  let rec check_instances errors instances =
    match Declarations.take_instances ctx with
    | [] -> (errors, List.rev instances)
    | decls ->
        define_declarations ctx decls;
        let jaf = decls @ generate_initializers ctx decls in
        check_instances
          (errors @ TypeAnalysis.check_types ctx jaf)
          (Jaf ("", jaf) :: instances)
  in
  let errors, instances = check_instances errors [] in
  if not (List.is_empty errors) then CompileError.raise_list errors;
  program @ instances

(* pass 4: Constant evaluation and variable allocation. Constant evaluation
   reads expressions of other files, so it runs after the type analysis of
   all files. *)
let allocation_pass ctx program =
  let allocate_variables = VariableAlloc.allocator ctx in
  List.iter program ~f:(function
    | Jaf (_, jaf) ->
        ConstEval.evaluate_constant_expressions ctx jaf;
        GlobalInit.write_initvals ctx jaf;
        allocate_variables jaf
    | Hll _ -> ())

(* pass 5: Code generation *)
(* Emits the code of the declarations of a source file with the code
   generator of the AIN version. *)
let generate_code ?eof ctx jaf_name decls debug_info =
  if ctx.version >= 1100 then
    CodegenV11.compile ?eof ctx jaf_name decls debug_info
  else Codegen.compile ?eof ctx jaf_name decls debug_info

let codegen_pass ctx program debug_info =
  List.iter program ~f:(function
    | Jaf (jaf_name, jaf) ->
        (* TODO: disable in release builds *)
        SanityCheck.check_invariants ctx jaf;
        generate_code ctx jaf_name jaf debug_info
    | Hll _ -> ())

let compile ctx sources debug_info read_file =
  let program = parse_pass ctx sources read_file in
  let program = layout_pass ctx program in
  let program = type_check_pass ctx program in
  allocation_pass ctx program;
  codegen_pass ctx program debug_info
