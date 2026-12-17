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

open Base
open Stdlib.Printf
open Loc
open Type
open Ast
open Instructions
open Decompiled

let lambda_context lambdas =
  {
    func = Ain.ain.func.(0);
    struc = None;
    name = "";
    body = { txt = Block []; addr = -1; end_addr = -1 };
    lambdas;
  }

type op_prec =
  | PREC_COMMA
  | PREC_ASSIGN
  | PREC_QUESTION
  | PREC_LOGOR
  | PREC_LOGAND
  | PREC_BITOR
  | PREC_BITXOR
  | PREC_BITAND
  | PREC_EQUAL
  | PREC_ORDER
  | PREC_BITSHIFT
  | PREC_ADD
  | PREC_MUL
  | PREC_UNARY
  | PREC_DOT
[@@deriving enum]

(* suppress "unused value" warning *)
let _ = (min_op_prec, max_op_prec, op_prec_of_enum)

type op_associativity = Left | Right

let print_string = Buffer.add_string

let print_list sep f pr l =
  List.iteri l ~f:(fun i x ->
      if i > 0 then print_string pr sep;
      f pr x)

let prec_value p = op_prec_to_enum p * 2
let open_paren prec op_prec out = if prec > op_prec then print_string out "("
let close_paren prec op_prec out = if prec > op_prec then print_string out ")"

let format_float f =
  (* Try to find the shortest decimal representation that perfectly
     reconstructs the original 32-bit float value (round-trip safety). *)
  let s =
    let b = Int32.bits_of_float f in
    let s = Printf.sprintf "%.7g" f in
    if Int32.(b = bits_of_float (Float.of_string s)) then s
    else
      let s = Printf.sprintf "%.8g" f in
      if Int32.(b = bits_of_float (Float.of_string s)) then s
      else Printf.sprintf "%.9g" f
  in
  if String.mem s '.' || String.mem s 'e' then s else s ^ ".0"

let escape_map = [ ('\t', 't'); ('\r', 'r'); ('\n', 'n'); ('\x00', '0') ]

let escape_sq =
  String.Escaping.escape_gen_exn ~escape_char:'\\'
    ~escapeworthy_map:(('\'', '\'') :: escape_map)
  |> Staged.unstage

let escape_dq =
  String.Escaping.escape_gen_exn ~escape_char:'\\'
    ~escapeworthy_map:(('"', '"') :: escape_map)
  |> Staged.unstage

let pr_char out c =
  if Common.Sjis.is_valid c then (
    let buf = Buffer.create 2 in
    Buffer.add_char buf (Char.of_int_exn (c land 0xff));
    if c > 0xff then Buffer.add_char buf (Char.of_int_exn (c lsr 8));
    bprintf out "'%s'" (escape_sq (Common.Sjis.to_utf8 (Buffer.contents buf))))
  else bprintf out "%d" c

let strip_class_name s =
  match String.lsplit2 s ~on:'@' with None -> s | Some (_, right) -> right

(* The name of a member in the source. An event without accessors has the
   backing field "<name>". *)
let member_name (v : Ain.Variable.t) =
  Option.value (ClassDecl.event_name v) ~default:v.name

(* The name of a variable in the source. The source cannot have the names
   "<0>", "<1>", ... of the parameters of some lambdas in the AIN, so they are
   printed as "_0", "_1", .... *)
let variable_name (v : Ain.Variable.t) =
  match String.chop_prefix v.name ~prefix:"<" with
  | Some rest -> (
      match String.chop_suffix rest ~suffix:">" with
      | Some n
        when (not (String.is_empty n)) && String.for_all n ~f:Char.is_digit ->
          "_" ^ n
      | _ -> v.name)
  | None -> v.name

(* The name of a method of an enum, "E@name", that takes the value as the
   first argument. *)
let enum_method_name (f : Ain.Function.t) =
  match String.lsplit2 f.name ~on:'@' with
  | Some (enum, name) when Hashtbl.mem Ain.ain.enum_by_name enum -> Some name
  | _ -> None

let accessor_keyword : ClassDecl.accessor_kind -> string = function
  | Get -> "get"
  | Set -> "set"
  | Add -> "add"
  | Remove -> "remove"

(* "get; set;" for the accessors without bodies. *)
let accessor_declarations kinds =
  List.filter
    [ ClassDecl.Get; Set; Add; Remove ]
    ~f:(List.mem kinds ~equal:Poly.equal)
  |> List.map ~f:(fun k -> accessor_keyword k ^ ";")
  |> String.concat ~sep:" "

(* strip_qualifiers "a::b::c" returns "c" *)
let strip_qualifiers name =
  match String.rindex name ':' with
  | None -> name
  | Some i -> String.sub name ~pos:(i + 1) ~len:(String.length name - i - 1)

(* The name of the constructor of a class: the name of the class without its
   type arguments and qualifiers. *)
let class_name name = strip_qualifiers (Template.base_name name)
let pr_array_rank out rank = if rank > 1 then bprintf out "%@%d" rank

let pr_number out = function
  | Number n -> bprintf out "%ld" n
  | _ -> failwith "pr_number: non-number"

let pr_array_dims ?(pr_expr = pr_number) out dims =
  List.iter dims ~f:(fun e -> bprintf out "[%a]" pr_expr e)

type operator = { sym : string; prec : int; lprec : int; rprec : int }

let make_op sym prec assoc =
  let p = prec_value prec in
  match assoc with
  | Left -> { sym; prec = p; lprec = p; rprec = p + 1 }
  | Right -> { sym; prec = p; lprec = p + 1; rprec = p }

let incdec_op = function
  | Increment -> make_op "++" PREC_UNARY Left
  | Decrement -> make_op "--" PREC_UNARY Left

let operator insn =
  match insn with
  | PSEUDO_COMMA -> make_op "," PREC_COMMA Left
  | OBJSWAP _ -> make_op "<=>" PREC_ASSIGN Left
  | ASSIGN | F_ASSIGN | LI_ASSIGN | S_ASSIGN | R_ASSIGN | SR_ASSIGN | DG_ASSIGN
  | DG_SET | PSEUDO_FT_ASSIGNS _ | PSEUDO_ARRAY_ASSIGN | X_SET ->
      make_op "=" PREC_ASSIGN Right
  | PSEUDO_REF_ASSIGN -> make_op "<-" PREC_ASSIGN Right
  | PLUSA | F_PLUSA | LI_PLUSA | S_PLUSA | S_PLUSA2 | DG_PLUSA | DG_ADD ->
      make_op "+=" PREC_ASSIGN Right
  | MINUSA | F_MINUSA | LI_MINUSA | DG_MINUSA -> make_op "-=" PREC_ASSIGN Right
  | MULA | F_MULA | LI_MULA -> make_op "*=" PREC_ASSIGN Right
  | DIVA | F_DIVA | LI_DIVA -> make_op "/=" PREC_ASSIGN Right
  | MODA | LI_MODA -> make_op "%=" PREC_ASSIGN Right
  | ORA -> make_op "|=" PREC_ASSIGN Right
  | ANDA -> make_op "&=" PREC_ASSIGN Right
  | XORA -> make_op "^=" PREC_ASSIGN Right
  | PSEUDO_LOGOR -> make_op "||" PREC_LOGOR Left
  | PSEUDO_LOGAND -> make_op "&&" PREC_LOGAND Left
  | OR -> make_op "|" PREC_BITOR Left
  | XOR -> make_op "^" PREC_BITXOR Left
  | AND -> make_op "&" PREC_BITAND Left
  | EQUALE | S_EQUALE | F_EQUALE -> make_op "==" PREC_EQUAL Left
  | NOTE | S_NOTE | F_NOTE -> make_op "!=" PREC_EQUAL Left
  | R_EQUALE -> make_op "===" PREC_EQUAL Left
  | R_NOTE -> make_op "!==" PREC_EQUAL Left
  | LT | F_LT | S_LT -> make_op "<" PREC_ORDER Left
  | LTE | F_LTE | S_LTE -> make_op "<=" PREC_ORDER Left
  | GT | F_GT | S_GT -> make_op ">" PREC_ORDER Left
  | GTE | F_GTE | S_GTE -> make_op ">=" PREC_ORDER Left
  | LSHIFT -> make_op "<<" PREC_BITSHIFT Left
  | RSHIFT -> make_op ">>" PREC_BITSHIFT Left
  | LSHIFTA -> make_op "<<=" PREC_ASSIGN Right
  | RSHIFTA -> make_op ">>=" PREC_ASSIGN Right
  | ADD | F_ADD | LI_ADD | S_ADD -> make_op "+" PREC_ADD Left
  | SUB | F_SUB | LI_SUB -> make_op "-" PREC_ADD Left
  | MUL | F_MUL | LI_MUL -> make_op "*" PREC_MUL Left
  | DIV | F_DIV | LI_DIV -> make_op "/" PREC_MUL Left
  | MOD | LI_MOD | S_MOD _ -> make_op "%" PREC_MUL Left
  | INV | F_INV -> make_op "-" PREC_UNARY Right
  | NOT -> make_op "!" PREC_UNARY Right
  | COMPL -> make_op "~" PREC_UNARY Right
  | PSEUDO_NULL_COALESCE -> make_op "??" PREC_QUESTION Right
  | op ->
      Printf.failwithf "cannot print operator for %s" (show_instruction op) ()

(* The number of the parameters in the source. The second slot of a two-slot
   parameter is a void variable. *)
let nr_params (params : Ain.Variable.t list) =
  List.count params ~f:(fun v -> match v.type_ with Void -> false | _ -> true)

let pr_param_list pr_var out (params : Ain.Variable.t list) =
  let params =
    List.filter params ~f:(fun arg ->
        match arg.type_ with Void -> false | _ -> true)
  in
  print_list ", " pr_var out params

let is_builtin_hll = function
  | "Array" | "Delegate" | "Float" | "Int" | "String" -> Ain.ain.vers >= 8
  | _ -> false

type debug_mapping = { addr : int; src : int; line : int }

type debug_info = {
  mutable sources : string list;
  mutable current_src : int;
  mutable mappings : debug_mapping list;
}

let create_debug_info () = { sources = []; current_src = -1; mappings = [] }

let add_debug_info dbginfo addr file line =
  let src =
    match dbginfo.sources with
    | s :: _ when String.equal s file -> dbginfo.current_src
    | _ ->
        dbginfo.sources <- file :: dbginfo.sources;
        dbginfo.current_src <- dbginfo.current_src + 1;
        dbginfo.current_src
  in
  (* If multiple lines are mapped to the same address, discard all but the last line *)
  dbginfo.mappings <-
    { addr; src; line }
    ::
    (match dbginfo.mappings with
    | hd :: tl when hd.addr = addr -> tl
    | _ -> dbginfo.mappings)

let debug_info_to_json dbginfo =
  let sources = List.rev_map dbginfo.sources ~f:(fun s -> `String s) in
  let mappings =
    List.rev_map dbginfo.mappings ~f:(fun { addr; src; line } ->
        `List [ `Int addr; `Int src; `Int line ])
  in
  `Assoc
    [
      ("version", `String "alpha-1");
      ("sources", `List sources);
      ("mappings", `List mappings);
    ]

(* A name with type arguments, as the source has it. *)
let plain_name name =
  match if Ain.ain.vers >= 12 then Template.pieces name else None with
  | None -> name
  | Some pieces ->
      String.concat
        (List.map pieces ~f:(function
          | Literal s -> s
          | Arguments ts ->
              Template.argument_list
                (List.map ts ~f:Template.type_name_to_string)))

let rec pr_plain_type out = function
  | Any -> failwith "unresolved type"
  | Char -> failwith "variables cannot have Char type"
  | Int -> print_string out "int"
  | Float -> print_string out "float"
  | String -> print_string out "string"
  | Bool -> print_string out "bool"
  | LongInt -> print_string out "lint"
  | Void -> print_string out "void"
  | Struct n ->
      print_string out
        (if n < 0 then "struct" else plain_name Ain.ain.strt.(n).name)
  | IFace n -> print_string out (plain_name Ain.ain.strt.(n).name)
  | Array Any -> print_string out "array"
  | Array t when Ain.ain.vers >= 11 ->
      let elem = Buffer.create 16 in
      pr_plain_type elem t;
      (* ">>" is a shift operator. *)
      let sep =
        if String.is_suffix (Buffer.contents elem) ~suffix:">" then " " else ""
      in
      bprintf out "array<%s%s>" (Buffer.contents elem) sep
  | Array _ as t ->
      print_string out "array@";
      let base, rank = Type.array_base_and_rank t in
      pr_plain_type out base;
      pr_array_rank out rank
  | Ref t ->
      print_string out "ref ";
      pr_plain_type out t
  | VarRef t -> bprintf out "%a&" pr_plain_type t
  | IMainSystem -> print_string out "IMainSystem"
  | FuncType ftv -> (
      match Type.TypeVar.get_value ftv with
      | Id (n, _) -> print_string out (plain_name Ain.ain.fnct.(n).name)
      | Type t ->
          (* Output the first functype matching the inferred type *)
          let ft =
            Array.find_exn Ain.ain.fnct ~f:(fun ft ->
                Poly.(t = Ain.FuncType.to_type ft))
          in
          print_string out (plain_name ft.name)
      | Var -> print_string out "unknown_functype")
  | StructMember _ -> failwith "cannot happen"
  | Delegate dtv -> (
      match Type.TypeVar.get_value dtv with
      | Id (n, _) -> print_string out (plain_name Ain.ain.delg.(n).name)
      | Type t ->
          (* Output the first delegate type matching the inferred type *)
          let dt =
            Array.find_exn Ain.ain.delg ~f:(fun ft ->
                Poly.(t = Ain.FuncType.to_type ft))
          in
          print_string out (plain_name dt.name)
      | Var -> print_string out "unknown_delegate")
  | HllParam -> print_string out "hll_param"
  | Option t -> bprintf out "option<%a>" pr_plain_type t
  | Enum n | Enum2 n -> print_string out Ain.ain.enum.(n)
  | HllFunc -> print_string out "hll_func"

let type_string t =
  let buf = Buffer.create 16 in
  pr_plain_type buf t;
  Buffer.contents buf

type project_t = { name : string; output_dir : string; ain_minor_version : int }

class code_printer ?(print_addr = false) ?(dbginfo = create_debug_info ())
  ?(enums : enum_t array = [||]) (file : string) =
  object (self)
    val mutable out = Buffer.create 4096
    val mutable line = 1

    (* How the names of types are printed. It is not plain only while
       print_templates prints an instance of a template. *)
    val mutable names = Template.Names.plain

    (* True while the output goes to a scratch buffer. *)
    val mutable recording = false
    val mutable indent = 0
    val current_function = Stack.create ()

    (* The property whose hook is being printed. In a hook, the name of the
       property refers to its backing field. *)
    val mutable hook_property = None
    method get_buffer = out

    method print_newline =
      line <- line + 1;
      Buffer.add_char out '\n'

    method private print_indent = print_string out (String.make indent '\t')

    method private with_indent ?(delta = 1) f =
      indent <- indent + delta;
      f ();
      indent <- indent - delta

    method private addr_and_indent addr =
      if addr > 0 && not recording then add_debug_info dbginfo addr file line;
      if print_addr then bprintf out "/* %08x */" addr;
      self#print_indent

    method private println : 'a. ('a, Buffer.t, unit, unit) format4 -> 'a =
      fun fmt -> kbprintf (fun _ -> self#print_newline) out fmt

    method private pr_lvalue prec out lval =
      match lval with
      | NullPlace -> print_string out "NULL"
      | Var (StructPage, var) -> bprintf out "this.%s" (self#member_name var)
      | Var (_, var) -> print_string out (variable_name var)
      | Elem (array, index) ->
          bprintf out "%a[%a]"
            (self#pr_expr (prec_value PREC_DOT))
            array (self#pr_expr 0) index
      | Member (obj, memb) ->
          bprintf out "%a.%s"
            (self#pr_expr (prec_value PREC_DOT))
            obj (self#member_name memb)
      | Pointee e -> self#pr_expr (prec_value PREC_DOT) out e
      | Slot _ as lval ->
          failwith ("pr_lvalue: unresolved Slot " ^ show_lvalue lval)
      | IncDec (fix, op, lval) ->
          let op = incdec_op op in
          open_paren prec op.prec out;
          (match fix with
          | Prefix -> bprintf out "%s%a" op.sym (self#pr_lvalue prec) lval
          | Postfix -> bprintf out "%a%s" (self#pr_lvalue prec) lval op.sym);
          close_paren prec op.prec out

    method private member_name (v : Ain.Variable.t) =
      match hook_property with
      | Some name when String.equal v.name ("<" ^ name ^ ">") -> name
      | _ -> member_name v

    method private pr_expr ?parent_op prec out =
      function
      | Number n -> bprintf out "%ld" n
      | Boolean b -> print_string out (if b then "true" else "false")
      | Character c -> pr_char out (Int32.to_int_exn c)
      | Float x -> print_string out (format_float x)
      | EnumValue (e, n) -> (
          match
            List.find enums.(e).values ~f:(fun (_, value) ->
                Int32.equal value n)
          with
          | Some (name, _) -> bprintf out "%s::%s" enums.(e).name name
          | None -> bprintf out "%ld" n)
      | String s -> bprintf out "\"%s\"" (escape_dq s)
      | FuncAddr f -> bprintf out "&%a" (self#pr_name ~decl:false) f.name
      | MemberPointer (struc, slot) ->
          bprintf out "&%a::%s" self#pr_type (Struct struc)
            Ain.ain.strt.(struc).members.(slot).name
      | BoundMethod (_, ({ kind = Lambda; _ } as func)) -> (
          match
            List.find (Stack.top_exn current_function).lambdas ~f:(fun f ->
                Poly.equal f.func func)
          with
          | Some func -> self#print_function ~as_lambda:true func
          | None -> Printf.failwithf "unresolved lambda %s" func.name ())
      | BoundMethod (expr, { kind = Adder name | Remover name; _ }) ->
          bprintf out "%a.%s"
            (self#pr_expr (prec_value PREC_DOT))
            expr (strip_class_name name)
      | BoundMethod (Number -1l, f) ->
          bprintf out "&%a" (self#pr_name ~decl:false)
            (Ain.Function.parse_name f).name
      | BoundMethod (expr, f) ->
          let method_name =
            (Ain.Function.parse_name f).name
            |> String.chop_suffix_if_exists ~suffix:"::set"
          in
          bprintf out "%a.%a"
            (self#pr_expr (prec_value PREC_DOT))
            expr (self#pr_name ~decl:false) method_name
      | Load lval -> self#pr_lvalue prec out lval
      | RefTo lval -> self#pr_lvalue prec out lval
      | TempRef (_, e) -> self#pr_expr ?parent_op prec out e
      | New { struc; func = -1; args = [] } ->
          bprintf out "new %a" self#pr_type (Struct struc)
      | New { struc; args; _ } ->
          bprintf out "new %a(%a)" self#pr_type (Struct struc) self#pr_arg_list
            args
      | ArrayLiteral es -> bprintf out "[%a]" self#pr_arg_list es
      | Copy expr -> self#pr_expr ?parent_op prec out expr
      | Page StructPage -> print_string out "this"
      | Null -> print_string out "NULL"
      | Void -> print_string out "<void>" (* FIXME *)
      | OmittedArg -> ()
      | Option e -> bprintf out "%a?" (self#pr_expr (prec_value PREC_DOT)) e
      | UnaryOp (FTOI, expr) -> bprintf out "int(%a)" (self#pr_expr 0) expr
      | UnaryOp (ITOF, expr) -> bprintf out "float(%a)" (self#pr_expr 0) expr
      | UnaryOp (ITOLI, expr) -> bprintf out "lint(%a)" (self#pr_expr 0) expr
      | UnaryOp (ITOB, Number 0l) -> print_string out "false"
      | UnaryOp (ITOB, Number 1l) -> print_string out "true"
      | UnaryOp (ITOB, expr) -> self#pr_expr prec out expr
      | UnaryOp (STOI, expr) ->
          bprintf out "%a.Int()" (self#pr_expr (prec_value PREC_DOT)) expr
      | UnaryOp (I_STRING, expr) ->
          bprintf out "string(%a)" (self#pr_expr 0) expr
      | UnaryOp (insn, expr) ->
          let op = operator insn in
          open_paren prec op.prec out;
          bprintf out "%s%a" op.sym (self#pr_expr op.rprec) expr;
          close_paren prec op.prec out
      | BinaryOp (insn, lhs, rhs) ->
          let op = operator insn in
          self#pr_binary_op parent_op prec op lhs rhs
      | AssignOp (insn, lval, rhs) ->
          let op = operator insn in
          self#pr_binary_op parent_op prec op (Load lval) rhs
      | TernaryOp
          ( expr1,
            (Load (Pointee (Load (Var (_, { type_ = Ref Int; _ })))) as expr2),
            (Load (Pointee (Load (Var (_, { type_ = Ref Int; _ })))) as expr3)
          ) ->
          (* For Rance 9: ref_int = bool ? ref_int : ref_int
             Add casts so that the right hand side of the assignment is an int
             instead of a ref int *)
          let op_prec = prec_value PREC_QUESTION in
          open_paren prec op_prec out;
          bprintf out "%a ? int(%a) : int(%a)"
            (self#pr_expr (op_prec + 1))
            expr1
            (self#pr_expr (op_prec + 1))
            expr2 (self#pr_expr op_prec) expr3;
          close_paren prec op_prec out
      | TernaryOp (expr1, expr2, expr3) ->
          let op_prec = prec_value PREC_QUESTION in
          open_paren prec op_prec out;
          bprintf out "%a ? %a : %a"
            (self#pr_expr (op_prec + 1))
            expr1
            (self#pr_expr (op_prec + 1))
            expr2 (self#pr_expr op_prec) expr3;
          close_paren prec op_prec out
      | Call (Method (expr, { kind = Getter name; _ }), []) ->
          bprintf out "%a.%s"
            (self#pr_expr (prec_value PREC_DOT))
            expr (strip_class_name name)
      | Call (Method (expr, ({ kind = Adder _; _ } as f)), [ rhs ]) ->
          self#pr_binary_op parent_op prec (operator DG_PLUSA)
            (BoundMethod (expr, f))
            rhs
      | Call (Method (expr, ({ kind = Remover _; _ } as f)), [ rhs ]) ->
          self#pr_binary_op parent_op prec (operator DG_MINUSA)
            (BoundMethod (expr, f))
            rhs
      | Call (HllFunc (hll, f), obj :: args) when is_builtin_hll hll ->
          bprintf out "%a.%s(%a)"
            (self#pr_expr (prec_value PREC_DOT))
            obj f.name self#pr_arg_list args
      | Call (Function f, obj :: args) when Option.is_some (enum_method_name f)
        ->
          bprintf out "%a.%s(%a)"
            (self#pr_expr (prec_value PREC_DOT))
            obj
            (Option.value_exn (enum_method_name f))
            self#pr_arg_list args
      | Call (f, args) ->
          bprintf out "%a(%a)" self#pr_callable f self#pr_arg_list args
      | C_Ref (str, i) ->
          bprintf out "%a[%a]"
            (self#pr_expr (prec_value PREC_DOT))
            str (self#pr_expr 0) i
      | C_Assign (str, i, ch) ->
          self#pr_binary_op parent_op prec (operator ASSIGN) (C_Ref (str, i)) ch
      | PropertySet { obj; op = (INC | DEC) as op; func; _ } ->
          let op =
            incdec_op (if Poly.equal op INC then Increment else Decrement)
          in
          open_paren prec op.prec out;
          bprintf out "%s%a" op.sym
            (self#pr_expr (prec_value PREC_DOT))
            (BoundMethod (obj, func));
          close_paren prec op.prec out
      | PropertySet { obj; op; func; rhs } ->
          self#pr_binary_op parent_op prec (operator op)
            (BoundMethod (obj, func))
            rhs
      | InterfaceCast (sno, expr) ->
          bprintf out "%a(%a)" self#pr_type (Struct sno) (self#pr_expr 0) expr
      | EnumCast (enum, expr) ->
          bprintf out "%a(%a)" self#pr_type (Enum enum) (self#pr_expr 0) expr
      | CondDecl (v, InterfaceCast (sno, expr)) ->
          let op_prec = prec_value PREC_ORDER in
          open_paren prec op_prec out;
          bprintf out "%a is %a %s"
            (self#pr_expr (op_prec + 1))
            expr self#pr_type (Struct sno) (variable_name v);
          close_paren prec op_prec out
      | e ->
          eprintf "%s\n" (show_expr e);
          failwith "pr_expr: not implemented"

    method private pr_binary_op parent_op prec op lhs rhs =
      (* Match the AinDecompiler's parenthesizing rules. *)
      let prec' =
        match parent_op with
        | Some pop ->
            if prec = op.prec && not (String.equal pop.sym op.sym) then prec + 1
            else prec
        | None -> prec
      in
      let space = if String.equal op.sym "," then "" else " " in
      open_paren prec' op.prec out;
      bprintf out "%a%s%s %a"
        (self#pr_expr ~parent_op:op op.lprec)
        lhs space op.sym
        (self#pr_expr ~parent_op:op op.rprec)
        rhs;
      close_paren prec' op.prec out

    method private pr_callable out =
      function
      | Function func -> self#pr_name out func.name
      | FuncPtr (_, e) -> self#pr_expr (prec_value PREC_DOT) out e
      | Delegate (_, e) -> self#pr_expr (prec_value PREC_DOT) out e
      | SysCall n -> print_string out syscalls.(n).name
      | HllFunc (lib, func) -> bprintf out "%s.%s" lib func.name
      | Method (expr, func) ->
          bprintf out "%a.%a"
            (self#pr_expr (prec_value PREC_DOT))
            expr (self#pr_name ~decl:false)
            (strip_class_name func.name)
      | Builtin (insn, lval) ->
          bprintf out "%a.%s"
            (self#pr_lvalue (prec_value PREC_DOT))
            lval (builtin_method_name insn)
      | Builtin2 (insn, expr) ->
          bprintf out "%a.%s"
            (self#pr_expr (prec_value PREC_DOT))
            expr (builtin_method_name insn)

    method private pr_arg_list out args =
      print_list ", " (self#pr_expr 0) out args

    (* Prints the name of a type. *)
    method private pr_type out t =
      let name = type_string t in
      print_string out
        (if Template.Names.is_plain names then name
         else Template.Names.print names (Template.parse_type_name name))

    (* Prints a name that can have type arguments. [decl] is true for the name
       of the declaration that is being printed. *)
    method private pr_name ?(decl = false) out name =
      match if Ain.ain.vers >= 12 then Template.pieces name else None with
      | None -> print_string out name
      | Some pieces ->
          List.iter pieces ~f:(function
            | Literal s -> print_string out s
            | Arguments ts ->
                List.foldi ts ~init:[] ~f:(fun k strings t ->
                    Template.Names.print names ?param:(Option.some_if decl k) t
                    :: strings)
                |> List.rev |> Template.argument_list |> print_string out)

    method private pr_vartype out (arg : Ain.Variable.t) =
      bprintf out "%a" self#pr_type arg.type_

    method private pr_vardecl out (arg : Ain.Variable.t) =
      bprintf out "%a %s" self#pr_type arg.type_ (variable_name arg)

    (* The declaration of a local variable. *)
    method private pr_local_decl out (v : Ain.Variable.t) =
      match v.type_ with
      | Ref (IFace s) when List.is_empty Ain.ain.strt.(s).implementers ->
          (* A variable that refers to an object of a class through an
             interface. *)
          bprintf out "var %s" (variable_name v)
      | _ -> self#pr_vardecl out v

    method private pr_param out (arg : Ain.Variable.t) =
      self#pr_vardecl out arg;
      Option.iter (from_ain_variable arg).initval ~f:(fun e ->
          bprintf out " = %a" (self#pr_expr 0) e)

    (* Prints with [f] to a scratch buffer, with holes in place of the names
       of types. *)
    method private record f =
      let saved_out = out and saved_line = line in
      let scratch = Buffer.create 256 and holes = Template.Names.holes () in
      out <- scratch;
      names <- holes;
      recording <- true;
      Exn.protect ~f ~finally:(fun () ->
          out <- saved_out;
          line <- saved_line;
          names <- Template.Names.plain;
          recording <- false);
      (Buffer.contents scratch, Template.Names.recorded holes)

    method print_templates :
        'a.
        instance:('a -> Template.instance option) ->
        print:('a -> unit) ->
        'a list ->
        unit =
      fun ~instance ~print items ->
        let template_of item =
          Option.map (instance item) ~f:(fun (i : Template.instance) ->
              i.template)
        in
        let print_group group =
          List.map group ~f:(fun item ->
              let text, names = self#record (fun () -> print item) in
              let arguments =
                (Option.value_exn (instance item) : Template.instance).arguments
              in
              (item, { Template.arguments; text; names }))
          |> Template.restore
          |> List.iter ~f:(fun (item, strings) ->
              names <- Template.Names.filled strings;
              Exn.protect
                ~f:(fun () -> print item)
                ~finally:(fun () -> names <- Template.Names.plain))
        in
        let printed = Hash_set.Poly.create () in
        List.iter items ~f:(fun item ->
            match template_of item with
            | Some template when Template.Names.is_plain names ->
                if not (Hash_set.mem printed template) then (
                  Hash_set.add printed template;
                  print_group
                    (List.filter items ~f:(fun i ->
                         Poly.equal (template_of i) (Some template))))
            | _ -> print item)

    method print_function ?(as_lambda = false) (func : function_t) =
      self#print_func_signature ~as_lambda func;
      self#print_body ~inline:as_lambda func

    (* [inline] prints the braces of the body without the indent before the
       opening brace and the newline after the closing brace. *)
    method private print_body ~inline (func : function_t) =
      let pr_label = function
        | Address label -> self#println "label%d:" label
        | CaseInt (_, k) -> self#println "case %ld:" k
        | CaseStr (_, s) -> self#println "case \"%s\":" (escape_dq s)
        | Default _ -> self#println "default:"
      in
      let rec print_stmt ?(in_else_if = false) ?(is_lambda_top = false) stmt =
        match stmt.txt with
        | Block stmts ->
            if not is_lambda_top then self#addr_and_indent stmt.addr;
            self#println "{";
            self#with_indent (fun () -> print_stmt_list (List.rev stmts));
            let end_addr =
              match stmts with [] -> stmt.end_addr | s :: _ -> s.end_addr
            in
            self#addr_and_indent end_addr;
            if is_lambda_top then print_string out "}" else self#println "}"
        | Expression expr ->
            self#addr_and_indent stmt.addr;
            self#println "%a;" (self#pr_expr 0) expr
        | Return None ->
            self#addr_and_indent stmt.addr;
            self#println "return;"
        | Return (Some expr) ->
            self#addr_and_indent stmt.addr;
            self#println "return %a;" (self#pr_expr 0) expr
        | Break ->
            self#addr_and_indent stmt.addr;
            self#println "break;"
        | Continue ->
            self#addr_and_indent stmt.addr;
            self#println "continue;"
        | Goto (label, _) ->
            self#addr_and_indent stmt.addr;
            self#println "goto label%d;" label
        | VarDecl (var, None) ->
            self#addr_and_indent stmt.addr;
            self#println "%a;" self#pr_local_decl var
        | VarDecl (var, Some (_, Call (Builtin (A_ALLOC, _), dims))) ->
            self#addr_and_indent stmt.addr;
            self#println "%a%a;" self#pr_vardecl var
              (pr_array_dims ~pr_expr:(self#pr_expr 0))
              dims
        | VarDecl (var, Some (insn, e)) ->
            let op = operator insn in
            self#addr_and_indent stmt.addr;
            self#println "%a = %a;" self#pr_local_decl var
              (self#pr_expr ~parent_op:op op.rprec)
              e
        | IfElse (expr, stmt1, stmt2) -> (
            if not in_else_if then self#addr_and_indent stmt.addr;
            self#println "if (%a) {" (self#pr_expr 0) expr;
            self#with_indent (fun () ->
                print_stmt_list
                  (match stmt1.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ stmt1 ]));
            self#addr_and_indent stmt1.end_addr;
            print_string out "}";
            match stmt2.txt with
            | Block [] -> self#print_newline
            | IfElse _ ->
                print_string out " else ";
                print_stmt ~in_else_if:true stmt2
            | _ ->
                self#println " else {";
                self#with_indent (fun () ->
                    print_stmt_list
                      (match stmt2.txt with
                      | Block stmts -> List.rev stmts
                      | _ -> [ stmt2 ]));
                self#addr_and_indent stmt2.end_addr;
                self#println "}")
        | Switch (_, expr, body) ->
            self#addr_and_indent stmt.addr;
            self#println "switch (%a) {" (self#pr_expr 0) expr;
            self#with_indent (fun () ->
                print_stmt_list
                  (match body.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ body ]));
            self#addr_and_indent body.end_addr;
            self#println "}"
        | While (cond, body) ->
            self#addr_and_indent stmt.addr;
            self#println "while (%a) {" (self#pr_expr 0) cond;
            self#with_indent (fun () ->
                print_stmt_list
                  (match body.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ body ]));
            self#addr_and_indent body.end_addr;
            self#println "}"
        | DoWhile (body, cond) ->
            self#addr_and_indent stmt.addr;
            self#println "do {";
            self#with_indent (fun () ->
                print_stmt_list
                  (match body.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ body ]));
            self#addr_and_indent cond.addr;
            self#println "} while (%a);" (self#pr_expr 0) cond.txt
        | For (init, cond, inc, body) ->
            self#addr_and_indent stmt.addr;
            print_string out "for (";
            (match init with
            | None -> ()
            | Some { txt = Expression e; _ } -> self#pr_expr 0 out e
            | Some { txt = VarDecl (var, Some (insn, e)); _ } ->
                let op = operator insn in
                bprintf out "%a = %a" self#pr_vardecl var
                  (self#pr_expr ~parent_op:op op.rprec)
                  e
            | Some { txt; _ } ->
                Printf.failwithf "unexpected for-init statement: %s"
                  (show_statement txt) ());
            print_string out "; ";
            (match cond with None -> () | Some e -> self#pr_expr 0 out e);
            print_string out "; ";
            (match inc with None -> () | Some e -> self#pr_expr 0 out e);
            self#println ") {";
            self#with_indent (fun () ->
                print_stmt_list
                  (match body.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ body ]));
            self#addr_and_indent body.end_addr;
            self#println "}"
        | ForEach { rev; var; ivar; array; body } ->
            self#addr_and_indent stmt.addr;
            bprintf out "foreach%s (%s" (if rev then "_r" else "") var.name;
            Option.iter ivar ~f:(fun v -> bprintf out ", %s" v.name);
            self#println " : %a) {" (self#pr_expr 0) array;
            self#with_indent (fun () ->
                print_stmt_list
                  (match body.txt with
                  | Block stmts -> List.rev stmts
                  | _ -> [ body ]));
            self#addr_and_indent body.end_addr;
            self#println "}"
        | Label label ->
            self#with_indent ~delta:(-1) (fun () ->
                self#addr_and_indent stmt.addr;
                pr_label label)
        | Assert expr ->
            self#addr_and_indent stmt.addr;
            self#println "assert(%a);" (self#pr_expr 0) expr
        | ScenarioJump s ->
            self#addr_and_indent stmt.addr;
            self#println "jump %s;" s
        | Msg (s, Some (Call (f, []))) ->
            self#addr_and_indent stmt.addr;
            self#println "'%s' %a;" (escape_sq s) self#pr_callable f
        | Msg (s, Some e) ->
            self#addr_and_indent stmt.addr;
            self#println "'%s' %a;" (escape_sq s) (self#pr_expr 0) e
        | Msg (s, None) ->
            self#addr_and_indent stmt.addr;
            self#println "'%s';" (escape_sq s)
      and print_stmt_list = List.iter ~f:print_stmt in
      let body =
        match func.body.txt with
        | Block _ -> func.body
        | _ -> { func.body with txt = Block [ func.body ] }
      in
      Stack.push current_function func;
      print_stmt ~is_lambda_top:inline body;
      Stack.pop_exn current_function |> ignore

    method private print_func_signature ~as_lambda (func : function_t) =
      let return_type = func.func.return_type in
      (if not as_lambda then
         match func with
         | { struc = Some (struc : Ain.Struct.t); _ } ->
             let pr_name = self#pr_name ~decl:true in
             if String.equal func.name "0" then
               bprintf out "%a::%s" pr_name struc.name (class_name struc.name)
             else if String.equal func.name "1" then
               bprintf out "%a::~%s" pr_name struc.name (class_name struc.name)
             else
               bprintf out "%a %a::%a" self#pr_type return_type pr_name
                 struc.name pr_name func.name
         | { func = { kind = Label; _ }; _ } -> bprintf out "#%s" func.name
         | _ ->
             bprintf out "%a %a" self#pr_type return_type
               (self#pr_name ~decl:true) func.name);
      (* Default arguments of a method are allowed only in its class
         declaration. *)
      let pr_param =
        if
          Option.is_some func.struc
          || Option.is_some (ClassDecl.static_method func.func)
        then self#pr_vardecl
        else self#pr_param
      in
      bprintf out "(%a)" (pr_param_list pr_param) (Ain.Function.args func.func);
      if as_lambda then bprintf out " => %a " self#pr_type return_type
      else self#print_newline

    method print_interface_decl (decl : ClassDecl.Interface.t) =
      self#println "interface %s {" decl.struc.struc.name;
      self#with_indent (fun () ->
          List.iter decl.members ~f:(fun m ->
              self#print_indent;
              match m with
              | Method func ->
                  bprintf out "%a %s" self#pr_type func.return_type
                    (strip_class_name func.name);
                  self#println "(%a);"
                    (pr_param_list self#pr_vardecl)
                    (Ain.Function.args func)
              | Property { name; type_; accessors } ->
                  self#println "%a %s { %s }" self#pr_type type_ name
                    (accessor_declarations accessors)
              | Event { name; type_ } ->
                  self#println "event %a %s;" self#pr_type type_ name));
      self#println "};"

    method print_class_decl (decl : ClassDecl.t) =
      let struc = decl.struc in
      bprintf out "class %a" (self#pr_name ~decl:true) struc.struc.name;
      if not (Array.is_empty struc.struc.interfaces) then (
        bprintf out " implements ";
        print_list ", "
          (fun out (iface : Ain.Struct.interface) ->
            print_string out Ain.ain.strt.(iface.struct_type).name)
          out
          (Array.to_list struc.struc.interfaces));
      self#println " {";
      self#println "public:";
      let print_member (m : ClassDecl.member) =
        self#print_indent;
        Option.iter (ClassDecl.member_save_name m) ~f:(fun save_name ->
            bprintf out "[save_name(\"%s\")] " (escape_dq save_name));
        match m with
        | Field v ->
            self#pr_vardecl out v.v;
            pr_array_dims out v.dims;
            Option.iter v.initval ~f:(fun e ->
                bprintf out " = %a" (self#pr_expr 0) e);
            self#println ";"
        | Event (name, v) ->
            self#println "event %a %s;" self#pr_type v.v.type_ name
        | Property p -> self#print_property p
      in
      (* A blank line separates the member variables from the events and the
         properties. *)
      let print_members () =
        let is_field : ClassDecl.member -> bool = function
          | Field _ -> true
          | Event _ | Property _ -> false
        in
        Stack.push current_function (lambda_context struc.initval_lambdas);
        List.fold decl.members ~init:None ~f:(fun prev m ->
            Option.iter prev ~f:(fun prev ->
                if Bool.(is_field m <> is_field prev) then self#print_newline);
            print_member m;
            Some m)
        |> ignore;
        Stack.pop_exn current_function |> ignore
      in
      (* The name of a method in the declaration of its class. *)
      let own_name (func : function_t) =
        match ClassDecl.static_method func.func with
        | Some (_, name) -> name
        | None -> func.name
      in
      let print_method (func : function_t) =
        let pr_name = self#pr_name ~decl:true in
        self#print_indent;
        (match ClassDecl.static_method func.func with
        | Some (_, name) ->
            bprintf out "static %a %a" self#pr_type func.func.return_type
              pr_name name
        | None when String.equal func.name "0" ->
            bprintf out "%s" (class_name struc.struc.name)
        | None when String.equal func.name "1" ->
            bprintf out "~%s" (class_name struc.struc.name)
        | None ->
            bprintf out "%a %a" self#pr_type func.func.return_type pr_name
              func.name);
        self#println "(%a);"
          (pr_param_list self#pr_param)
          (Ain.Function.args func.func)
      in
      let print_methods () =
        self#print_templates decl.methods ~print:print_method
          ~instance:(fun func ->
            Template.instance_of (own_name func)
              ~nr_params:(nr_params (Ain.Function.args func.func)))
      in
      self#with_indent (fun () ->
          print_members ();
          if
            (not (List.is_empty decl.members))
            && not (List.is_empty decl.methods)
          then self#print_newline;
          print_methods ());
      self#println "};"

    (* The braces and the statements of an accessor or a hook, after its
       keyword. *)
    method private print_part_body keyword (func : function_t) =
      self#print_indent;
      bprintf out "%s " keyword;
      self#print_body ~inline:true func;
      self#print_newline

    method private print_property (p : ClassDecl.property) =
      let hook_keyword : ClassDecl.hook_kind -> string = function
        | Preset -> "preset"
        | Postset -> "postset"
        | Post -> "post"
      in
      if p.is_event then print_string out "event ";
      bprintf out "%a %s {" self#pr_type p.type_ p.name;
      (match (p.accessors, p.hooks) with
      | Auto kinds, [] -> bprintf out " %s }" (accessor_declarations kinds)
      | accessors, hooks ->
          self#print_newline;
          self#with_indent (fun () ->
              (match accessors with
              | Auto kinds ->
                  (* An event with the hook post has the accessors add and
                     remove without their declaration. *)
                  if not p.is_event then (
                    self#print_indent;
                    self#println "%s" (accessor_declarations kinds))
              | Bodies accessors ->
                  List.iter accessors ~f:(fun (k, func) ->
                      self#print_part_body (accessor_keyword k) func));
              hook_property <- Some p.name;
              List.iter hooks ~f:(fun (k, func) ->
                  self#print_part_body (hook_keyword k) func);
              hook_property <- None);
          self#print_indent;
          print_string out "}");
      (match p.backing_field with
      | Some { initval = Some e; _ } -> bprintf out " = %a;" (self#pr_expr 0) e
      | _ -> ());
      self#print_newline

    method print_enum_decl (enum : enum_t) =
      self#println "enum %s {" enum.name;
      self#with_indent (fun () ->
          List.iteri enum.values ~f:(fun i (name, n) ->
              if i > 0 then self#println ",";
              self#print_indent;
              bprintf out "%s = %ld" name n);
          if not (List.is_empty enum.values) then self#print_newline);
      self#println "};"

    method print_functype_decl keyword (ft : Ain.FuncType.t) =
      if String.contains ft.name '@' then ()
      else (
        bprintf out "%s %a %a " keyword self#pr_type ft.return_type
          (self#pr_name ~decl:true) ft.name;
        match Ain.FuncType.args ft with
        | [] -> self#println "(void);"
        | args -> self#println "(%a);" (pr_param_list self#pr_vartype) args)

    method print_globals (globals : variable list) (lambdas : function_t list) =
      (* The second slot of a two-slot variable is a void variable. *)
      let globals =
        List.filter globals ~f:(fun v ->
            match v.v.type_ with Void -> false | _ -> true)
      in
      let groups =
        List.group globals ~break:(fun a b ->
            a.v.group_index <> b.v.group_index)
      in
      let print_group =
        List.iter ~f:(fun (v : variable) ->
            self#print_indent;
            Option.iter (ClassDecl.save_name v.v) ~f:(fun save_name ->
                bprintf out "[save_name(\"%s\")] " (escape_dq save_name));
            self#pr_vardecl out v.v;
            pr_array_dims out v.dims;
            Option.iter v.initval ~f:(fun e ->
                bprintf out " = %a" (self#pr_expr 0) e);
            self#println ";")
      in
      Stack.push current_function (lambda_context lambdas);
      List.iter groups ~f:(fun group ->
          match (List.hd_exn group).v.group_index with
          | -1 -> print_group group
          | gindex ->
              self#println "globalgroup %s {" Ain.ain.objg.(gindex);
              self#with_indent (fun () -> print_group group);
              self#println "}");
      Stack.pop_exn current_function |> ignore

    method print_constants =
      if Ain.ain.vers >= 6 then (
        self#println "const bool true = 1;";
        self#println "const bool false = 0;")
      else (
        self#println "const int true = 1;";
        self#println "const int false = 0;");
      self#print_newline

    method private print_hll_function hll_types lib (func : Ain.HLL.function_t)
        =
      bprintf out "%a %s" self#pr_type
        (HllTypes.return_type hll_types lib func)
        func.name;
      match HllTypes.params hll_types lib func with
      | [] -> self#println "(void);"
      | args -> self#println "(%a);" (pr_param_list self#pr_vardecl) args

    method print_hll hll_types (hll : Ain.HLL.t) =
      (* A function is a duplicate if an earlier function has the same name and
         the same parameter types. Otherwise it is an overload. In AIN v12, a
         duplicate is the readonly version of a function. The VM finds the
         implementation of an HLL function by its index, so the source declares
         the duplicate. *)
      let printed = Hashtbl.create (module String) in
      Array.iter hll.functions ~f:(fun func ->
          let arg_types = Ain.HLL.arg_types func in
          if
            List.mem
              (Hashtbl.find_multi printed func.name)
              arg_types ~equal:Poly.equal
          then (if Ain.ain.vers < 12 then print_string out "// (duplicated) ")
          else Hashtbl.add_multi printed ~key:func.name ~data:arg_types;
          self#print_hll_function hll_types hll.name func)

    method print_hll_inc =
      self#println "SystemSource = {";
      let printed = Hash_set.create (module String) in
      Array.iter Ain.ain.hll0 ~f:(fun hll ->
          if Hash_set.mem printed hll.name then
            Stdio.eprintf
              "Warning: %s: Removing duplicate HLL include for %s.hll\n" file
              hll.name
          else (
            Hash_set.add printed hll.name;
            self#println "\t\"%s.hll\",\t\"%s\"," hll.name hll.name));
      self#println "}"

    method print_inc srcs =
      self#println "Source = {";
      List.iter srcs ~f:(fun src -> self#println "\t\"%s\"," src);
      self#println "}"

    method print_pje (proj : project_t) =
      self#println "// Project Environment File";
      self#println "Encoding = \"UTF-8\"";
      self#println "ProjectName = \"%s\"" proj.name;
      self#print_newline;
      self#println "CodeName = \"%s.ain\"" proj.name;
      self#print_newline;
      self#println "#define _AINVERSION %d" Ain.ain.vers;
      if proj.ain_minor_version <> 0 then
        self#println "#define _AINMINORVERSION %d" proj.ain_minor_version;
      self#println "#define _KEYCODE 0x%08lX" Ain.ain.keyc;
      self#println "#define _ISAI2FILE %B" Ain.ain.is_ai2;
      self#print_newline;
      self#println "GameVersion = %ld" Ain.ain.gver;
      self#print_newline;
      self#println "// Settings for each directory";
      self#println "SourceDir = \".\"";
      self#println "HLLDir = \"HLL\"";
      self#println "ObjDir = \"OBJ\"";
      self#println "OutputDir = \"%s\"" proj.output_dir;
      self#print_newline;
      self#println "Source = {";
      self#println "\t\"main.inc\",";
      self#println "}"

    method print_debug_info =
      debug_info_to_json dbginfo |> Yojson.Basic.to_string |> print_string out
  end
