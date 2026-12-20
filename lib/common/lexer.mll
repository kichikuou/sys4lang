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

{
open Base
open Parser

exception Error

(* Unquote & splice string literals or messages *)
let unquote quote s =
  let buf = Buffer.create (String.length s) in
  let rec loop i in_text =
    if i < String.length s then
      match String.get s i with
      | c when Char.equal c quote ->
          loop (i+1) (not in_text)
      | '\\' ->
          let c = match String.get s (i+1) with
          | 'r' -> '\r'
          | 'n' -> '\n'
          | 't' -> '\t'
          (* TODO: warn about invalid escape sequences *)
          | a   -> a
          in
          Buffer.add_char buf c;
          loop (i+2) in_text
      | c ->
          if in_text then Buffer.add_char buf c;
          loop (i+1) in_text
  in
  loop 0 false;
  Buffer.contents buf

let process_string = unquote '"'
let process_message = unquote '\''

let keyword_table = Hashtbl.create (module String)
let () =
  List.iter ~f:(fun (kwd, tok) -> Hashtbl.add_exn keyword_table ~key:kwd ~data:tok)
            [ "void",         VOID;
              "int",          INT;
              "lint",         LINT;
              "float",        FLOAT;
              "bool",         BOOL;
              "string",       STRING;
              "hll_param",    HLL_PARAM;
              "hll_func",     HLL_FUNC;
              "if",           IF;
              "else",         ELSE;
              "while",        WHILE;
              "do",           DO;
              "for",          FOR;
              "switch",       SWITCH;
              "case",         CASE;
              "default",      DEFAULT;
              "goto",         GOTO;
              "continue",     CONTINUE;
              "break",        BREAK;
              "return",       RETURN;
              "jump",         JUMP;
              "jumps",        JUMPS;
              "assert",       ASSERT;
              "NULL",         NULL;
              "this",         THIS;
              "new",          NEW;
              "const",        CONST;
              "ref",          REF;
              "array",        ARRAY;
              "functype",     FUNCTYPE;
              "delegate",     DELEGATE;
              "struct",       STRUCT;
              "class",        CLASS;
              "private",      PRIVATE;
              "public",       PUBLIC;
              "enum",         ENUM;
              "__FILE__",     FILE_MACRO;
              "__LINE__",     LINE_MACRO;
              "__DATE__",     DATE_MACRO;
              "__TIME__",     TIME_MACRO;
              "globalgroup",  GLOBALGROUP;
              "unknown_functype", UNKNOWN_FUNCTYPE;
              "unknown_delegate", UNKNOWN_DELEGATE;
            ]

let v11_keyword_table = Hashtbl.copy keyword_table
let () =
  List.iter ~f:(fun (kwd, tok) -> Hashtbl.add_exn v11_keyword_table ~key:kwd ~data:tok)
            [ "foreach",      FOREACH;
              "foreach_r",    FOREACH_R;
              "event",        EVENT;
            ]

let v12_keyword_table = Hashtbl.copy v11_keyword_table
let () =
  List.iter ~f:(fun (kwd, tok) -> Hashtbl.add_exn v12_keyword_table ~key:kwd ~data:tok)
            [ "static",       STATIC;
              "interface",    INTERFACE;
              "implements",   IMPLEMENTS;
              "is",           IS;
              "as",           AS;
              "var",          VAR;
            ]

(* The lexical rules that depend on the AIN version. *)
type dialect = {
  keywords : (string, token) Hashtbl.t;
  (* A '<' immediately after an identifier starts type arguments. *)
  generic_identifiers : bool;
}

let word dialect s =
  match Hashtbl.find dialect.keywords s with
  | Some kw -> kw
  | None -> IDENTIFIER(s)

(* Gives the last [n] bytes of the current token back to the input. *)
let rewind lexbuf n =
  let open Lexing in
  lexbuf.lex_curr_pos <- lexbuf.lex_curr_pos - n;
  lexbuf.lex_curr_p <-
    { lexbuf.lex_curr_p with pos_cnum = lexbuf.lex_curr_p.pos_cnum - n }
}

let u  = ['\x80'-'\xbf']
let u2 = ['\xc2'-'\xdf']
let u3 = ['\xe0'-'\xef']
let u4 = ['\xf0'-'\xf4']

let uch = u2 u | u3 u u | u4 u u u

let b  = ['0' '1']
let bp = '0' ['b' 'B']
let o  = ['0'-'7']
let op = '0' ['o' 'O']
let d  = ['0'-'9']
let h  = ['a'-'f' 'A'-'F' '0'-'9']
let hp = '0' ['x' 'X']
let l  = ['a'-'z' 'A'-'Z' '_'] | uch
let a  = ['a'-'z' 'A'-'Z' '_' '0'-'9'] | uch
let e  = ['E' 'e'] ['+' '-']? d+
let p  = ['P' 'p'] ['+' '-']? d+
let es = '\\' ( ['\'' '"' '?' '\\' 'a' 'b' 'f' 'n' 'r' 't' 'v'] | 'x' h+ )
let ws = [' ' '\t']
let sc = [^ '\\' '\n' '"'] | es
let mc = [^ '\\' '\n' '\''] | es

rule read dialect = parse
    [' ' '\t' '\r']         { read dialect lexbuf } (* skip blanks *)
  | "//" [^ '\n']*          { read dialect lexbuf }
  | "/*"                    { block_comment dialect lexbuf }
  | ['\n' ]                 { Lexing.new_line lexbuf; read dialect lexbuf }
  | d+ as n                 { I_CONSTANT(Int.of_string n) }
  | (bp b+) as n            { I_CONSTANT(Int.of_string n) }
  | (op o+) as n            { I_CONSTANT(Int.of_string n) }
  | (hp h+) as n            { I_CONSTANT(Int.of_string n) }
  | (d+ e) as n             { F_CONSTANT(Float.of_string n) }
  | (d* '.' d+ e?) as n     { F_CONSTANT(Float.of_string n) }
  | (d+ '.' e?) as n        { F_CONSTANT(Float.of_string n) }
  | (hp h+ p) as n          { F_CONSTANT(Float.of_string n) }
  | (hp h* '.' h+ p) as n   { F_CONSTANT(Float.of_string n) }
  | (hp h+ '.' p) as n      { F_CONSTANT(Float.of_string n) }
  | ("'" mc* "'") as s      { C_CONSTANT(process_message s) }
  | ('"' sc* '"' ws*)+ as s { S_CONSTANT(process_string s) }
  | '+'                     { PLUS }
  | '-'                     { MINUS }
  | '*'                     { TIMES }
  | '/'                     { DIV }
  | '%'                     { MOD }
  | "<<"                    { LSHIFT }
  | ">>"                    { RSHIFT }
  | '&'                     { BITAND }
  | '|'                     { BITOR }
  | '^'                     { BITXOR }
  | "&&"                    { AND }
  | "||"                    { OR }
  | '<'                     { LT }
  | '>'                     { GT }
  | "<="                    { LTE }
  | ">="                    { GTE }
  | "=="                    { EQUAL }
  | "!="                    { NEQUAL }
  | "==="                   { REF_EQUAL }
  | "!=="                   { REF_NEQUAL }
  | "++"                    { INC }
  | "--"                    { DEC }
  | '~'                     { BITNOT }
  | '!'                     { LOGNOT }
  | '('                     { LPAREN }
  | ')'                     { RPAREN }
  | '['                     { LBRACKET }
  | ']'                     { RBRACKET }
  | '{'                     { LBRACE }
  | '}'                     { RBRACE }
  | '?'                     { QUESTION }
  | "?."                    { QDOT }
  | "??"                    { QQ }
  | '='                     { ASSIGN }
  | "+="                    { PLUSASSIGN }
  | "-="                    { MINUSASSIGN }
  | "*="                    { TIMESASSIGN }
  | "/="                    { DIVIDEASSIGN }
  | "%="                    { MODULOASSIGN }
  | "|="                    { ORASSIGN }
  | "^="                    { XORASSIGN }
  | "&="                    { ANDASSIGN }
  | "<<="                   { LSHIFTASSIGN }
  | ">>="                   { RSHIFTASSIGN }
  | "<-"                    { REFASSIGN }
  | "=>"                    { FATARROW }
  | "<=>"                   { SWAP }
  | '.'                     { DOT }
  | ','                     { COMMA }
  | ':'                     { COLON }
  | "::"                    { COCO }
  | ';'                     { SEMICOLON }
  | '@'                     { AT }
  | '#'                     { HASH }
  | (l a*) as s             { word dialect s }
  | (l a*) as s '<' ['<' '=' '-']
                            { rewind lexbuf 2; word dialect s }
  | (l a*) as s '<'         {
                              match word dialect s with
                              | IDENTIFIER s when dialect.generic_identifiers ->
                                  GENERIC_IDENTIFIER(s)
                              | tok -> rewind lexbuf 1; tok
                            }
  | _                       { raise Error }
  | eof                     { EOF }

and block_comment dialect = parse
    "*/"      { read dialect lexbuf }
  | [^ '\n']  { block_comment dialect lexbuf }
  | ['\n']    { Lexing.new_line lexbuf; block_comment dialect lexbuf }
  | eof       { raise Error }

{
(* The lexer for an AIN version, which is the major version * 100 + the minor
   version. *)
let token ~version =
  read
    (if version >= 1200 then
       { keywords = v12_keyword_table; generic_identifiers = true }
     else if version >= 1100 then
       { keywords = v11_keyword_table; generic_identifiers = false }
     else { keywords = keyword_table; generic_identifiers = false })
}
