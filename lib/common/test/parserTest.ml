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

(* Parses the statements of a function body, and prints them. *)
let parse ~version body =
  let lexbuf = Lexing.from_string ("void f() {" ^ body ^ "}") in
  match Parser.jaf (Lexer.token ~version) lexbuf with
  | [ Jaf.Function { body = Some stmts; _ } ] ->
      List.iter stmts ~f:(fun s -> Stdio.print_endline (Jaf.stmt_to_string s))
  | _ -> Stdio.print_endline "unexpected declarations"
  | exception (Lexer.Error | Parser.Error) -> Stdio.print_endline "Syntax error"

let%expect_test "'<' after an identifier in AIN v12" =
  parse ~version:1200 "x = a < b;";
  [%expect {| x = a < b; |}];
  parse ~version:1200 "x = a<b;";
  [%expect {| Syntax error |}];
  parse ~version:1200 "x = a<<b; x = a<=b; a<-b; a<=>b;";
  [%expect {|
    x = a << b;
    x = a <= b;
    a <- b;
    a <=> b;
    |}];
  parse ~version:1200
    "Pair<int, ref C> p; x = Max<int>(1, 2); o.Set<string>(s);";
  [%expect
    {|
    Unresolved<Pair<int, ref Unresolved<C>>> Unresolved<Pair<int, ref Unresolved<C>>> p
    x = Max<int>(1, 2);
    o.Set<string>(s);
    |}];
  parse ~version:1200
    "array<int> a; array<array<int> > b; array<Pair<int, int> > c;";
  [%expect
    {|
    array@int array@int a
    array@int@2 array@int@2 b
    array@Unresolved<Pair<int, int>> array@Unresolved<Pair<int, int>> c
    |}];
  parse ~version:1200 "array<array<int>> b;";
  [%expect {| Syntax error |}]

let%expect_test "'<' after an identifier before AIN v12" =
  parse ~version:1100 "x = a<b; x = a<b>c;";
  [%expect {|
    x = a < b;
    x = a < b > c;
    |}];
  parse ~version:1100 "array<int> a;";
  [%expect {| array@int array@int a |}];
  parse ~version:1100 "Pair<int, int> p;";
  [%expect {| Syntax error |}]

let%expect_test "'as' cast and 'is' pattern in AIN v12" =
  parse ~version:1200 "x = s as C === NULL;";
  [%expect {| x = s as Unresolved<C> === NULL; |}];
  parse ~version:1200 "x = (s as C)?.m ?? 0;";
  [%expect {| x = s as Unresolved<C>?.m ?? 0; |}];
  parse ~version:1200 "x = s as Box<int>;";
  [%expect {| x = s as Unresolved<Box<int>>; |}];
  parse ~version:1200 "if (s is Box<int> b) {}";
  [%expect {| if (s is Unresolved<Box<int>> b) ; else ; |}];
  parse ~version:1200 "x = s as ref C;";
  [%expect {| Syntax error |}];
  parse ~version:1100 "int as = 1; x = as;";
  [%expect {|
    int int as = 1
    x = as;
    |}]
