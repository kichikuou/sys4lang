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
open Compiler

let type_test ?(ain_version = (4, 0)) ?(hlls = []) input =
  let major, minor = ain_version in
  let ctx = Jaf.create_context (Ain.create major minor) in
  let debug_info = DebugInfo.create () in
  let sources =
    List.map (fun (name, _) -> Pje.Hll (name ^ ".hll", name)) hlls
    @ [ Pje.Jaf "-" ]
  in
  let read_file file =
    match List.assoc_opt (Filename.remove_extension file) hlls with
    | Some hll -> hll
    | None -> input
  in
  try
    Compile.compile ctx sources debug_info read_file;
    Stdio.print_endline "ok"
  with CompileError.Compile_error e ->
    CompileError.print_error e (fun _ -> Some input)

let%expect_test "empty jaf" =
  type_test {||};
  [%expect {| ok |}]

let%expect_test "empty function" =
  type_test {|
    void f() {}
  |};
  [%expect {| ok |}]

let%expect_test "syntax error" =
  type_test {|
    int c = ;
  |};
  [%expect
    {|
    -:2:13-14: Syntax error
        2 |     int c = ;
                        ^ |}]

let%expect_test "undefined variable" =
  type_test {|
    int c = foo;
  |};
  [%expect
    {|
    -:2:13-16: Undefined variable: foo
        2 |     int c = foo;
                        ^^^ |}]

let%expect_test "multiline error" =
  type_test {|
      void f(int x) {
        f(3,
          4);
      }
    |};
  [%expect
    {|
    -:3:9-4:13: Wrong number of arguments to function f (expected 1; got 2)
        3 |         f(3,
        4 |           4); |}]

let%expect_test "not lvalue error" =
  type_test {|
    ref int c = 3;
  |};
  [%expect
    {|
    -:2:13-18: Not an lvalue: 3
        2 |     ref int c = 3;
                        ^^^^^ |}]

let%expect_test "constants are not lvalues" =
  type_test ~ain_version:(11, 0)
    {|
      const int K = 1;
      ref int g = K;
    |};
  type_test ~ain_version:(11, 0)
    {|
      struct S { const int K = 1; };
      void f(S s) { s.K = 2; }
    |};
  type_test ~ain_version:(12, 0)
    {|
      enum E { A };
      void f() { ref E r = E::A; }
    |};
  [%expect
    {|
    -:3:15-20: Not an lvalue: K
        3 |       ref int g = K;
                          ^^^^^
    -:3:21-28: Not an lvalue: s.K
        3 |       void f(S s) { s.K = 2; }
                                ^^^^^^^
    -:3:24-32: Not an lvalue: E::A
        3 |       void f() { ref E r = E::A; }
                                   ^^^^^^^^
    |}]

let%expect_test "undefined type error" =
  type_test {|
    undef_t c;
  |};
  [%expect
    {|
    -:2:5-12: Undefined type: undef_t
        2 |     undef_t c;
                ^^^^^^^ |}]

let%expect_test "type error" =
  type_test {|
    void f() {
      int x = "s";
      return 1;
    }
  |};
  [%expect
    {|
      -:3:15-18: Type error: expected int; got string
          3 |       int x = "s";
                            ^^^
      -:4:14-15: Type error: expected void; got int
          4 |       return 1;
                           ^ |}]

let%expect_test "uninitialized constant" =
  type_test {|
    const int c;    // ok
    const string s; // error
  |};
  [%expect
    {|
      -:3:18-19: Const variable lacks initializer
          3 |     const string s; // error
                               ^
    |}]

let%expect_test "function call" =
  type_test
    {|
      functype void func(int x);
      void f_int(int x) {}
      void f_float(float x) {}
      void f_ref_int(ref int x) {}
      void f_ref_float(ref float x) {}
      void f_func(func x) {}

      void test() {
        int i;
        ref int ri;
        f_int(3);         // ok
        f_int(3.0);       // ok
        f_int(ri);        // ok
        f_float(3);       // ok
        f_float(3.0);     // ok
        f_float(ri);      // ok
        f_ref_int(NULL);  // ok
        f_ref_int(3);     // error
        f_ref_int(i);     // ok;
        f_ref_int(ri);    // ok
        f_ref_float(3);   // error
        f_ref_float(i);   // error
        f_ref_float(ri);  // error
        f_func(&f_int);   // ok
        f_func(&f_float); // error
        f_func(NULL);     // ok
        f_func("f_int");  // error
      }
    |};
  [%expect
    {|
    -:19:19-20: Not an lvalue: 3
       19 |         f_ref_int(3);     // error
                              ^
    -:22:21-22: Not an lvalue: 3
       22 |         f_ref_float(3);   // error
                                ^
    -:23:21-22: Type error: expected ref float; got int
       23 |         f_ref_float(i);   // error
                                ^
    -:24:21-23: Type error: expected ref float; got ref int
       24 |         f_ref_float(ri);  // error
                                ^^
    -:26:16-24: Type error: expected func; got void(float)
       26 |         f_func(&f_float); // error
                           ^^^^^^^^
    -:28:16-23: Type error: expected func; got string
       28 |         f_func("f_int");  // error
                           ^^^^^^^
    |}]

let%expect_test "comma operator dereferences ref" =
  type_test
    {|
      void f_int(int x) {}
      void f_float(float x) {}

      void test() {
        int i;
        ref int ri;
        f_int((i, ri));       // comma value is ref int -> deref to int: ok
        f_float((i, ri));     // deref then coerce to float: ok
        f_int((i, (i, ri)));  // nested comma: ok
        int j = (i, ri);      // comma in initializer: ok
      }
    |};
  [%expect {| ok |}]

let%expect_test "default parameter" =
  type_test
    {|
      int g;
      void f(int required, int optional = 0) {}
      void err(int x = "") {}
      void test() {
        f();  // arity error
        f(3);
        f(1, 2);
        f(3,);
        f(, 2);  // missing argument
        f(1, 2, 3);  // arity error
        f(1, 2,);  // arity error
        array@int a1;
        array@int@2 a2;
        a1.Numof();  // ok
        a2.Numof();  // arity error
      }
    |};
  [%expect
    {|
      -:4:24-26: Type error: expected int; got string
          4 |       void err(int x = "") {}
                                     ^^
      -:6:9-12: Wrong number of arguments to function f (expected 2; got 0)
          6 |         f();  // arity error
                      ^^^
      -:10:9-15: Missing argument #0
         10 |         f(, 2);  // missing argument
                      ^^^^^^
      -:11:9-19: Wrong number of arguments to function f (expected 2; got 3)
         11 |         f(1, 2, 3);  // arity error
                      ^^^^^^^^^^
      -:12:9-17: Wrong number of arguments to function f (expected 2; got 3)
         12 |         f(1, 2,);  // arity error
                      ^^^^^^^^
      -:16:9-19: Wrong number of arguments to function Numof (expected 1; got 0)
         16 |         a2.Numof();  // arity error
                      ^^^^^^^^^^ |}]

let%expect_test "non-constant default parameter" =
  type_test
    {|
      int g;
      class C {
        void f(int x = g);
      };
      void C::f(int x) {}
    |};
  [%expect
    {|
    -:4:16-25: Value of const variable is not constant
        4 |         void f(int x = g);
                           ^^^^^^^^^ |}]

let%expect_test "parameter names in method definition" =
  type_test
    {|
      class C {
      public:
        int f(int a, int b = 1);
      };
      int C::f(int x, int y) { return x + y; }
      void test() {
        C c;
        c.f(1);
      }
    |};
  [%expect {| ok |}]

let%expect_test "default parameter in method definition" =
  type_test
    {|
      class C {
        void f(int x);
      };
      void C::f(int x = 1) {}
    |};
  [%expect
    {|
    -:5:17-26: Default argument values must be specified in the declaration
        5 |       void C::f(int x = 1) {}
                            ^^^^^^^^^
    |}]

let%expect_test "return statement" =
  type_test
    {|
      functype void func();
      void f_void() {
        return;    // ok
        return 3;  // error
      }
      int f_int() {
        return;      // error
        return 3;    // ok
        return 3.0;  // ok
        return "s";  // error
      }
      ref int f_ref_int() {
        int i;
        ref int ri;
        ref float rf;
        return NULL;  // ok
        return i;     // ok
        return ri;    // ok
        return rf;    // error
      }
      func f_func() {
        return NULL;     // ok
        return &f_void;  // ok
        return &f_int;   // error
      }
    |};
  [%expect
    {|
    -:5:16-17: Type error: expected void; got int
        5 |         return 3;  // error
                           ^
    -:8:9-16: Type error: expected int; got void
        8 |         return;      // error
                    ^^^^^^^
    -:11:16-19: Type error: expected int; got string
       11 |         return "s";  // error
                           ^^^
    -:20:16-18: Type error: expected ref int; got ref float
       20 |         return rf;    // error
                           ^^
    -:25:16-22: Type error: expected func; got int()
       25 |         return &f_int;   // error
                           ^^^^^^
    |}]

let%expect_test "variable declarations" =
  type_test
    {|
      void f() {
        ref int ri = NULL;       // ok
      }
    |};
  [%expect {| ok |}]

let%expect_test "class declarations" =
  type_test
    {|
      class C {
        C(void);
        ~C();
      };
      C::C(void) {}
      C::~C() {}
    |};
  [%expect {| ok |}]

let%expect_test "undefined method" =
  type_test {|
      class C {
        int f();
      };
    |};
  [%expect
    {|
    -:3:9-17: No definition of C::f found
        3 |         int f();
                    ^^^^^^^^ |}]

let%expect_test "private members" =
  type_test
    {|
      class C {
        int priv_func() {}
        int priv_memb;
      public:
        int pub_func() {}
        int pub_memb;
      };
      void test() {
        C c;
        c.pub_func();
        c.priv_func();  // error
        c.pub_memb;
        c.priv_memb;    // error
      }
    |};
  [%expect
    {|
    -:12:9-20: C::priv_func is not public
       12 |         c.priv_func();  // error
                    ^^^^^^^^^^^
    -:14:9-20: C::priv_memb is not public
       14 |         c.priv_memb;    // error
                    ^^^^^^^^^^^ |}]

let%expect_test "private method with out-of-class definition" =
  type_test
    {|
      class C {
      private:
        int priv_func();
      public:
        int pub_func();
      };
      int C::priv_func() { return 0; }
      int C::pub_func() { return 0; }
      void test() {
        C c;
        c.pub_func();
        c.priv_func();  // error
      }
    |};
  [%expect
    {|
    -:13:9-20: C::priv_func is not public
       13 |         c.priv_func();  // error
                    ^^^^^^^^^^^ |}]

let%expect_test "Member access for temporary object" =
  type_test
    {|
      class C {
      public:
        int n;
        void f() {}
      };
      C get_C() { C c; return c; }
      void test() {
        get_C().n;
        get_C().f();
      }
    |};
  [%expect
    {|
      -:9:9-18: Member access not allowed for temporary object
          9 |         get_C().n;
                      ^^^^^^^^^
      -:10:9-18: Member access not allowed for temporary object
         10 |         get_C().f();
                      ^^^^^^^^^ |}]

let%expect_test "RefAssign operator" =
  type_test
    {|
      const int false = 0;
      struct S {
        int f;
        ref int rf;
        void m(ref S other);
      };
      ref int ref_val() { return NULL; }
      ref S ref_S() { return NULL; }
      int g_i;
      ref int g_ri;
      void S::m(ref S other) {
        int a = 1, b = 2;
        ref int ra = a;
        S s;
        ra <- ra;         // ok
        ra <- a;          // ok
        a <- ra;          // error: lhs is not a reference
        NULL <- ra;       // error: lhs can't be the NULL keyword
        ra <- NULL;       // ok
        ra <- ref_val();  // ok
        ra <- ref_S();    // error: referenced type mismatch
        ra <- 3;          // error: rhs is not a lvalue
        ref_val() <- ra;  // error: lhs is not a variable
        s.rf <- ra;       // ok
        s.f <- ra;        // error: lhs is not a reference
        other <- this;    // ok
        this <- other;    // error: lhs is not a reference
        g_ri <- ra;       // ok
        g_i <- ra;        // error: lhs is not a reference
        false <- NULL;    // error: lhs is not a reference
        undefined <- ra;  // error: undefined is not defined
        ref S rs = new S; // ok
      }
    |};
  [%expect
    {|
    -:18:9-10: Type error: expected ref int; got int
       18 |         a <- ra;          // error: lhs is not a reference
                    ^
    -:19:9-13: Type error: expected ref int; got null
       19 |         NULL <- ra;       // error: lhs can't be the NULL keyword
                    ^^^^
    -:22:15-22: Type error: expected ref int; got ref S
       22 |         ra <- ref_S();    // error: referenced type mismatch
                          ^^^^^^^
    -:23:9-17: Not an lvalue: 3
       23 |         ra <- 3;          // error: rhs is not a lvalue
                    ^^^^^^^^
    -:24:9-18: Type error: expected ref int; got ref int
       24 |         ref_val() <- ra;  // error: lhs is not a variable
                    ^^^^^^^^^
    -:26:9-12: Type error: expected ref int; got int
       26 |         s.f <- ra;        // error: lhs is not a reference
                    ^^^
    -:28:9-23: Not an lvalue: this
       28 |         this <- other;    // error: lhs is not a reference
                    ^^^^^^^^^^^^^^
    -:30:9-12: Type error: expected ref int; got int
       30 |         g_i <- ra;        // error: lhs is not a reference
                    ^^^
    -:31:9-14: Type error: expected ref null; got int
       31 |         false <- NULL;    // error: lhs is not a reference
                    ^^^^^
    -:32:9-18: Undefined variable: undefined
       32 |         undefined <- ra;  // error: undefined is not defined
                    ^^^^^^^^^
    |}]

let%expect_test "RefEqual operator" =
  type_test
    {|
      const int false = 0;
      struct S {
        int f;
        ref int rf;
        void m(ref S other);
      };
      ref int ref_int() { return NULL; }
      ref S ref_S() { return NULL; }
      int g_i;
      ref int g_ri;
      void S::m(ref S other) {
        int a = 1, b = 2;
        ref int ra = a;
        S s;
        ra === ra;         // ok
        ra === a;          // ok
        a === ra;          // error: lhs is not a reference
        NULL === ra;       // error: lhs can't be the NULL keyword
        ra === NULL;       // ok
        ra === ref_int();  // ok
        ra === ref_S();    // error: referenced type mismatch
        ref_S() === ra;    // error: referenced type mismatch
        ra === 3;          // error: rhs is not a lvalue
        ref_int() === ra;  // ok
        s.rf === ra;       // ok
        s.f === ra;        // error: lhs is not a reference
        other === this;    // ok
        this === other;    // ok
        this === NULL;     // ok
        this === ra;       // error: referenced type mismatch
        s === other;       // error: lhs is not a reference
        ref_S() === this;  // ok
        ref_S() === NULL;  // ok
        g_ri === ra;       // ok
        g_i === ra;        // error: lhs is not a reference
        false === NULL;    // error: lhs is not a reference
        undefined === ra;  // error: undefined is not defined
      }
    |};
  [%expect
    {|
    -:18:9-10: Type error: expected ref int; got int
       18 |         a === ra;          // error: lhs is not a reference
                    ^
    -:19:9-20: Not an lvalue: NULL
       19 |         NULL === ra;       // error: lhs can't be the NULL keyword
                    ^^^^^^^^^^^
    -:22:16-23: Type error: expected ref int; got ref S
       22 |         ra === ref_S();    // error: referenced type mismatch
                           ^^^^^^^
    -:23:21-23: Type error: expected ref S; got ref int
       23 |         ref_S() === ra;    // error: referenced type mismatch
                                ^^
    -:24:9-17: Not an lvalue: 3
       24 |         ra === 3;          // error: rhs is not a lvalue
                    ^^^^^^^^
    -:27:9-12: Type error: expected ref int; got int
       27 |         s.f === ra;        // error: lhs is not a reference
                    ^^^
    -:31:18-20: Type error: expected ref S; got ref int
       31 |         this === ra;       // error: referenced type mismatch
                             ^^
    -:32:9-10: Type error: expected ref S; got S
       32 |         s === other;       // error: lhs is not a reference
                    ^
    -:36:9-12: Type error: expected ref int; got int
       36 |         g_i === ra;        // error: lhs is not a reference
                    ^^^
    -:37:9-14: Type error: expected ref null; got int
       37 |         false === NULL;    // error: lhs is not a reference
                    ^^^^^
    -:38:9-18: Undefined variable: undefined
       38 |         undefined === ra;  // error: undefined is not defined
                    ^^^^^^^^^
    |}]

let%expect_test "implicit dereference" =
  type_test
    {|
      int f() {
        ref int r;
        for (r = 10; r; r--) {
          switch (r) {
            case 1:
              r + r || r;
          }
        }
        return r;
      }
    |};
  [%expect {| ok |}]

let%expect_test "label_is_a_statement" =
  type_test
    {|
      void f() {
        switch (1) {
          case 1:
          default:
        }
        if (1)
          label1:
        else
          label2:
      }
    |};
  [%expect {| ok |}]

let%expect_test "jump statement" =
  type_test
    {|
      void f() {
        jump sf;  // ok
        jump f;   // error : f is not a scenario function
        jumps sf; // error: jumps expects a string
      }
      #sf() {
        return;   // error: return from a scenario function
      }
    |};
  [%expect
    {|
    -:4:9-16: f is not a scenario function
        4 |         jump f;   // error : f is not a scenario function
                    ^^^^^^^
    -:5:15-17: Type error: expected string; got void()
        5 |         jumps sf; // error: jumps expects a string
                          ^^
    -:8:9-16: cannot return from scenario function
        8 |         return;   // error: return from a scenario function
                    ^^^^^^^
    |}]

let%expect_test "functype and delegate versions" =
  List.iter
    (fun (major, minor) ->
      List.iter
        (fun decl ->
          Stdio.printf "v%d.%d %s: " major minor decl;
          type_test ~ain_version:(major, minor) (decl ^ " void f(void);"))
        [ "functype"; "delegate" ])
    [ (6, 0); (6, 10); (6, 20) ];
  [%expect
    {|
    v6.0 functype: ok
    v6.0 delegate: -:1:1-23: delegate requires AIN version 6.10 or later
        1 | delegate void f(void);
            ^^^^^^^^^^^^^^^^^^^^^^
    v6.10 functype: ok
    v6.10 delegate: ok
    v6.20 functype: -:1:1-23: functype is not supported in AIN version 6.20 or later
        1 | functype void f(void);
            ^^^^^^^^^^^^^^^^^^^^^^
    v6.20 delegate: ok
    |}]

let%expect_test "functype assignment" =
  type_test
    {|
      functype void ft(void);
      functype void ft2(void);
      functype void ft3(int);
      void f(ft f) {
        ft2 f2 = f;  // ok
        ft3 f3 = f;  // error
      }
    |};
  [%expect
    {|
      -:7:18-19: Type error: expected ft3; got ft
          7 |         ft3 f3 = f;  // error
                               ^ |}]

let%expect_test "boolean ops" =
  type_test
    {|
      void f(bool b1, bool b2) {
        b1 = b2;         // ok
        b1 == b2;        // ok
        b1 != b2;        // ok
        b1 + b2;         // error
        b1 || b2 && b1;  // ok
        b1 & b2 ^ b1;    // ok
        b1 < b2;         // error
      }
    |};
  [%expect
    {|
      -:6:9-16: invalid operation on boolean type
          6 |         b1 + b2;         // error
                      ^^^^^^^
      -:9:9-16: invalid operation on boolean type
          9 |         b1 < b2;         // error
                      ^^^^^^^ |}]

let%expect_test "method declaration mismatch" =
  type_test
    {|
      class C {
        void f(int x);
      };
      void C::f() {}
    |};
  [%expect
    {|
      -:5:7-21: Function signature mismatch
          5 |       void C::f() {}
                    ^^^^^^^^^^^^^^ |}]

let%expect_test "duplicated function definition" =
  type_test
    {|
      class C {
        void f() {}
      };
      void C::f() {}
    |};
  [%expect
    {|
      -:5:7-21: Duplicate function definition
          5 |       void C::f() {}
                    ^^^^^^^^^^^^^^ |}]

let%expect_test "undeclared method" =
  type_test {|
      class C {};
      void C::f() {}
    |};
  [%expect
    {|
      -:3:7-21: f is not declared in class C
          3 |       void C::f() {}
                    ^^^^^^^^^^^^^^ |}]

let%expect_test "wrong constructor name" =
  type_test {|
      class C {
        X();
      };
    |};
  [%expect
    {|
      -:3:9-13: constructor name doesn't match struct name
          3 |         X();
                      ^^^^ |}]

let%expect_test "forbidden array expressions" =
  type_test
    {|
      void f(ref array@int ra) {
        array@int a;
        a;
        for (;; a) {}
        ra, 1;
      }
    |};
  [%expect
    {|
    -:4:9-10: array expression not allowed here
        4 |         a;
                    ^
    -:5:17-18: array expression not allowed here
        5 |         for (;; a) {}
                            ^
    -:6:9-11: array expression not allowed here
        6 |         ra, 1;
                    ^^
    |}]

let%expect_test "Array.Sort() callback" =
  type_test
    {|
      struct S {};
      int int_compare(int a, int b) { return 0; }
      int S_compare(ref S a, ref S b) { return 0; }
      void f() {
        array@int ai;
        ai.Sort();  // ok
        ai.Sort(&int_compare);  // ok
        ai.Sort(&S_compare);  // error
        array@S as;
        as.Sort();  // error
        as.Sort(&S_compare);  // ok
        as.Sort(&int_compare);  // error
        array@bool ab;
        ab.Sort();  // error
      }
    |};
  [%expect
    {|
    -:9:17-27: Type error: expected int(int, int); got int(ref S, ref S)
        9 |         ai.Sort(&S_compare);  // error
                            ^^^^^^^^^^
    -:11:9-18: Wrong number of arguments to function Sort (expected 1; got 0)
       11 |         as.Sort();  // error
                    ^^^^^^^^^
    -:13:17-29: Type error: expected int(ref S, ref S); got int(int, int)
       13 |         as.Sort(&int_compare);  // error
                            ^^^^^^^^^^^^
    -:15:9-18: Sort() is not supported for array@bool
       15 |         ab.Sort();  // error
                    ^^^^^^^^^
    |}]

let%expect_test "Array.SortBy()" =
  type_test
    {|
      struct S {
        int i;
        lint li;
        string s;
        ref S rs;
      };
      struct T {
        int i;
      };
      void f() {
        array@S a;
        a.SortBy(&S::i);  // ok
        a.SortBy(&S::li);  // ok
        a.SortBy(&S::s);  // ok
        a.SortBy(&S::rs);  // error
        a.SortBy(&T::i);  // error
        array@int ai;
        ai.SortBy(&S::i);  // error
      }
    |};
  [%expect
    {|
    -:16:18-24: Type error: expected S::(int | string); got S::ref S
       16 |         a.SortBy(&S::rs);  // error
                             ^^^^^^
    -:17:18-23: Type error: expected S::(int | string); got T::int
       17 |         a.SortBy(&T::i);  // error
                             ^^^^^
    -:19:9-25: SortBy() is not supported for array@int
       19 |         ai.SortBy(&S::i);  // error
                    ^^^^^^^^^^^^^^^^
    |}]

let%expect_test "switch type error" =
  type_test
    {|
      void f() {
        switch (1) {
          case "a":
            break;
        }
      }
    |};
  [%expect
    {|
      -:4:11-20: string case in int switch
          4 |           case "a":
                        ^^^^^^^^^ |}]

let%expect_test "stray case" =
  type_test
    {|
      void f() {
        switch (1) {
          if (1) {
            case 1:  // this is OK
              break;
          }
        }
        case 2:
      }
    |};
  [%expect
    {|
    -:9:9-16: switch case outside of switch statement
        9 |         case 2:
                    ^^^^^^^ |}]

let%expect_test "type name declared twice" =
  type_test {|
      struct X {};
      functype void X();
    |};
  [%expect
    {|
    -:3:7-25: X is already declared
        3 |       functype void X();
                  ^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "members of different kinds with the same name" =
  type_test
    {|
      class C {
        int x;
        void x() {}
      };
    |};
  [%expect
    {|
    -:4:9-20: x is already declared as a member variable
        4 |         void x() {}
                    ^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      delegate void D();
      class C {
        int P { get; set; }
        event D P;
      };
    |};
  [%expect
    {|
    -:5:9-19: P is already declared as a property
        5 |         event D P;
                    ^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      delegate void D();
      class C {
        event D E { add; remove; }
        event D E;
      };
    |};
  [%expect
    {|
    -:5:9-19: E is already declared as an event
        5 |         event D E;
                    ^^^^^^^^^^
    |}]

let%expect_test "overloads" =
  type_test ~ain_version:(11, 0)
    {|
      class C {
        void f(int x);
        void f(string s);
      };
      void C::f(int x) {}
      void C::f(string s) {}
      void C::f(float x) {}
    |};
  [%expect
    {|
    -:8:7-28: Function signature mismatch
        8 |       void C::f(float x) {}
                  ^^^^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      void f(int x) {}
      void f(string s) {}
      void f(int y) {}
    |};
  [%expect
    {|
    -:4:7-23: Duplicate function definition
        4 |       void f(int y) {}
                  ^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      void f(int x) {}
      int f(int x) { return x; }
    |};
  [%expect
    {|
    -:3:7-33: f conflicts with an overload that differs only in ref or return type
        3 |       int f(int x) { return x; }
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      class C {
        void f(int x);
        int f(int x);
      };
    |};
  [%expect
    {|
    -:4:9-22: f conflicts with an overload that differs only in ref or return type
        4 |         int f(int x);
                    ^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(12, 0)
    {|
      void f<T>(T x) {}
      int f<T>(T x) { return 0; }
    |};
  [%expect
    {|
    -:3:7-34: f conflicts with an overload that differs only in ref or return type
        3 |       int f<T>(T x) { return 0; }
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      void f(int x, string s) {}
      void f(ref int x, string s) {}
    |};
  [%expect
    {|
    -:3:7-37: f conflicts with an overload that differs only in ref or return type
        3 |       void f(ref int x, string s) {}
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      class C {
        void f(int x);
        void f(ref int x);
      };
    |};
  [%expect
    {|
    -:4:9-27: f conflicts with an overload that differs only in ref or return type
        4 |         void f(ref int x);
                    ^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(12, 0)
    {|
      void f<T>(T x) {}
      void f<T>(ref T x) {}
    |};
  [%expect
    {|
    -:3:7-28: f conflicts with an overload that differs only in ref or return type
        3 |       void f<T>(ref T x) {}
                  ^^^^^^^^^^^^^^^^^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      void f(ref int x) {}
      void f(ref float x) {}
    |};
  [%expect {| ok |}]

let%expect_test "property before AIN v11" =
  type_test {|
      class C {
        int P { get; set; }
      };
    |};
  [%expect
    {|
    -:3:9-28: properties and events require AIN version 11 or later
        3 |         int P { get; set; }
                    ^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "invalid accessors" =
  let test members =
    type_test ~ain_version:(11, 0)
      (Printf.sprintf "delegate void D(); class C { %s };" members)
  in
  test "int P { get; add; }";
  [%expect
    {|
    -:1:43-47: invalid accessor: add
        1 | delegate void D(); class C { int P { get; add; } };
                                                      ^^^^
    |}];
  test "event D E { add; remove; set; }";
  [%expect
    {|
    -:1:55-59: invalid accessor: set
        1 | delegate void D(); class C { event D E { add; remove; set; } };
                                                                  ^^^^
    |}];
  test "int P { get; get; }";
  [%expect
    {|
    -:1:43-47: duplicate accessor: get
        1 | delegate void D(); class C { int P { get; get; } };
                                                      ^^^^
    |}];
  test "int P { get; set {} }";
  [%expect
    {|
    -:1:43-49: accessors with a body and accessors without a body in one declaration
        1 | delegate void D(); class C { int P { get; set {} } };
                                                      ^^^^^^
    |}]

let v12_test ?hlls input = type_test ~ain_version:(12, 0) ?hlls input

let%expect_test "class cast is a reference" =
  v12_test
    {|
      interface I { int Area(); };
      class C implements I {
      public:
        int Area() { return 1; }
        void m(ref I s, ref C r, C a);
      };
      void C::m(ref I s, ref C r, C a) {
        s as C === NULL;     // ok
        s as C === r;        // ok
        s as C === a;        // ok
        r === s as C;        // ok
        s as C === s;        // error: referenced type mismatch
        a === s as C;        // error: lhs is not a reference
        ref C q = s as C;    // ok
        int n = (s as C).Area();           // ok
        n = (s as C)?.Area() ?? 0;         // ok
        C b = s as C;        // error: a class variable cannot hold the object
      }
    |};
  [%expect
    {|
    -:13:20-21: Type error: expected ref C; got ref I
       13 |         s as C === s;        // error: referenced type mismatch
                               ^
    -:14:9-10: Type error: expected ref C; got C
       14 |         a === s as C;        // error: lhs is not a reference
                    ^
    -:18:11-21: A class variable cannot hold an interface reference.
       18 |         C b = s as C;        // error: a class variable cannot hold the object
                      ^^^^^^^^^^
    |}]

let%expect_test "interface declarations" =
  v12_test
    {|
      interface I {
        int P { get { return 1; } }
      };
    |};
  [%expect
    {|
    -:3:17-34: accessor body in an interface
        3 |         int P { get { return 1; } }
                            ^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      interface I {
        int P { get; preset {} }
      };
    |};
  [%expect
    {|
    -:3:22-31: invalid accessor: preset
        3 |         int P { get; preset {} }
                                 ^^^^^^^^^
    |}]

let%expect_test "interface implementations" =
  v12_test
    {|
      interface I {
        int Area();
      };
      class C implements I {
        float Area() { return 1.0; }
      };
    |};
  [%expect
    {|
    -:5:7-7:9: C does not implement I::Area
        5 |       class C implements I {
        6 |         float Area() { return 1.0; }
        7 |       };
    |}];
  v12_test
    {|
      interface I {
        string Name { get; set; }
      };
      class C implements I {
        string Name { get; }
      };
    |};
  [%expect
    {|
    -:5:7-7:9: C does not implement I::Name::set
        5 |       class C implements I {
        6 |         string Name { get; }
        7 |       };
    |}];
  v12_test {|
      struct S { int n; };
      class C implements S {};
    |};
  [%expect
    {|
    -:3:26-27: S is not an interface
        3 |       class C implements S {};
                                     ^
    |}]

let%expect_test "enum declarations" =
  type_test ~ain_version:(11, 0) {|
      enum E { A, B };
    |};
  [%expect
    {|
    -:2:7-23: enum types require AIN version 12 or later
        2 |       enum E { A, B };
                  ^^^^^^^^^^^^^^^^
    |}];
  v12_test {|
      enum { A, B };
    |};
  [%expect
    {|
    -:2:7-21: anonymous enum types not supported
        2 |       enum { A, B };
                  ^^^^^^^^^^^^^^
    |}];
  v12_test {|
      enum E { A = 1 << 2 };
    |};
  [%expect
    {|
    -:2:20-26: enum value must be an integer constant
        2 |       enum E { A = 1 << 2 };
                               ^^^^^^
    |}];
  v12_test {|
      enum E { A, B, A };
    |};
  [%expect
    {|
    -:2:7-26: duplicate enum value: A
        2 |       enum E { A, B, A };
                  ^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test {|
      enum E { A };
      struct E {};
    |};
  [%expect
    {|
    -:3:7-19: E is already declared
        3 |       struct E {};
                  ^^^^^^^^^^^^
    |}]

let%expect_test "static method declarations" =
  v12_test
    {|
      class C {
        static int f() { return 0; }
        int f(int x) { return x; }
      };
    |};
  [%expect
    {|
    -:4:9-35: f is already declared as a static method
        4 |         int f(int x) { return x; }
                    ^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      class C {
        static int f(int x);
      };
      int C::f(string s) { return 0; }
    |};
  [%expect
    {|
    -:5:7-39: Function signature mismatch
        5 |       int C::f(string s) { return 0; }
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "hooks" =
  let test ?(ain_version = (12, 0)) members =
    type_test ~ain_version
      (Printf.sprintf "delegate void D(); class C { %s };" members)
  in
  test ~ain_version:(11, 0) "int P { get; set; preset {} }";
  [%expect
    {|
    -:1:48-57: hooks require AIN version 12 or later
        1 | delegate void D(); class C { int P { get; set; preset {} } };
                                                           ^^^^^^^^^
    |}];
  test "int P { get; set; preset; }";
  [%expect
    {|
    -:1:48-55: missing body of preset
        1 | delegate void D(); class C { int P { get; set; preset; } };
                                                           ^^^^^^^
    |}];
  test "int P { get { return 1; } set {} postset {} }";
  [%expect
    {|
    -:1:63-73: hook of a property with accessor bodies
        1 | delegate void D(); class C { int P { get { return 1; } set {} postset {} } };
                                                                          ^^^^^^^^^^
    |}];
  test "int P { get; set; post {} }";
  [%expect
    {|
    -:1:48-55: invalid accessor: post
        1 | delegate void D(); class C { int P { get; set; post {} } };
                                                           ^^^^^^^
    |}];
  test "event D E { preset {} }";
  [%expect
    {|
    -:1:42-51: invalid accessor: preset
        1 | delegate void D(); class C { event D E { preset {} } };
                                                     ^^^^^^^^^
    |}]

let%expect_test "class without a constructor without parameters" =
  v12_test
    {|
      class C {
        C(int n);
      };
      C::C(int n) {}
      class D {
        C c;
      };
    |};
  [%expect
    {|
    -:7:11-12: C has no constructor without parameters
        7 |         C c;
                      ^
    |}];
  v12_test
    {|
      class C {
        C(int n);
        C();
      };
      C::C(int n) {}
      C::C() {}
      C g;
      ref C r;
    |};
  [%expect {| ok |}]

let%expect_test "templates" =
  v12_test
    {|
      class Pair<T1, T2> {
      public:
        Pair();
        T2 Second();
        T1 m_first;
        T2 m_second;
        ref Pair<T2, T1> m_swapped;
      };
      Pair<T1, T2>::Pair() {}
      B Pair<A, B>::Second() { return m_second; }
      delegate void Handler<T>(ref T target);
      Pair<string, array<int> > g_pair;
      Handler<Pair<int, int> > g_handler;
      DG_Func<int, string, void> g_func;
    |};
  [%expect {| ok |}];
  v12_test {|
      class Pair<T1, T2> {};
      Pair<int> g;
    |};
  [%expect
    {|
    -:3:7-16: expected 2 type arguments, got 1
        3 |       Pair<int> g;
                  ^^^^^^^^^
    |}];
  v12_test {|
      NoSuch<int> g;
    |};
  [%expect
    {|
    -:2:7-18: Undefined template: NoSuch
        2 |       NoSuch<int> g;
                  ^^^^^^^^^^^
    |}];
  v12_test {|
      class Box<T> {};
      delegate void Box<T>();
    |};
  [%expect
    {|
    -:3:7-30: Box is already declared
        3 |       delegate void Box<T>();
                  ^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      class Box<T> {
      public:
        void Set<U>(U v);
      };
      void Box<T>::Set<U>(U v) {}
    |};
  [%expect
    {|
    -:6:7-34: method templates of class templates not yet supported
        6 |       void Box<T>::Set<U>(U v) {}
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      class C {
      public:
        void f<T>(T x);
      };
      void C::g<T>(T x) {}
    |};
  [%expect
    {|
    -:6:7-27: g is not declared in class C
        6 |       void C::g<T>(T x) {}
                  ^^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      class C {
      public:
        void f<T>(T x);
      };
      void C::f<T>(T x, int n) {}
    |};
  [%expect
    {|
    -:6:7-34: Function signature mismatch
        6 |       void C::f<T>(T x, int n) {}
                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}];
  v12_test
    {|
      class C {
      public:
        void f();
        void f<T>(T x);
      };
    |};
  [%expect
    {|
    -:5:9-24: f is already declared as a method
        5 |         void f<T>(T x);
                    ^^^^^^^^^^^^^^^
    |}];
  v12_test {|
      interface I {
        void f<T>(T x);
      };
    |};
  [%expect
    {|
    -:3:9-24: method template in an interface
        3 |         void f<T>(T x);
                    ^^^^^^^^^^^^^^^
    |}]

let%expect_test "member initializers" =
  type_test {|
      struct S { int a = 1; };
    |};
  [%expect
    {|
    -:2:22-27: member initializers require AIN version 12 or later
        2 |       struct S { int a = 1; };
                                 ^^^^^
    |}];
  type_test ~ain_version:(11, 0)
    {|
      class C { public: int P { get; set; } = 1; };
    |};
  [%expect
    {|
    -:2:25-49: member initializers require AIN version 12 or later
        2 |       class C { public: int P { get; set; } = 1; };
                                    ^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

(* The tests of AIN v11 have errors, so that the compiler stops after type
   analysis. *)
let v11_test ?(hlls = []) input =
  let ctx = Jaf.create_context (Ain.create 11 0) in
  let sources =
    List.map (fun (name, _) -> Pje.Hll (name ^ ".hll", name)) hlls
    @ [ Pje.Jaf "-" ]
  in
  let read_file file =
    match List.assoc_opt (Filename.remove_extension file) hlls with
    | Some hll -> hll
    | None -> input
  in
  try
    Compile.compile ctx sources (DebugInfo.create ()) read_file;
    Stdio.print_endline "ok"
  with CompileError.Compile_error e ->
    CompileError.print_error e (fun file ->
        if String.equal file "-" then Some input else None)

let%expect_test "property accessors" =
  v11_test
    {|
    class C {
    public:
      int R { get { return 1; } }
      int W { set { } }
      ref int Ref { get { return m; } set { } }
      float F { get { return 1.0; } set { } }
      delegate_t D { get { return d; } set { } }
      int m;
      delegate_t d;
    };
    delegate void delegate_t();
    void f(ref C c, int n) {
      c.R = 1;
      n = c.W;
      c.W += 1;
      c.Ref = n;
      c.Ref += 1;
      c.Ref++;
      c.R <- n;
      c.W++;
      ++c.F;
      c.F %= 2;
      c.D += NULL;
      c.Ref <- n;
      c.F += 1;
      ++c.m;
    }
  |};
  [%expect
    {|
    -:14:7-14: No set accessor: R
       14 |       c.R = 1;
                  ^^^^^^^
    -:15:11-14: No get accessor: W
       15 |       n = c.W;
                      ^^^
    -:16:7-15: No get accessor: W
       16 |       c.W += 1;
                  ^^^^^^^^
    -:17:7-16: Use <- to assign to a ref property.
       17 |       c.Ref = n;
                  ^^^^^^^^^
    -:18:7-17: Compound assignment to a ref property is not supported
       18 |       c.Ref += 1;
                  ^^^^^^^^^^
    -:19:7-14: Increment and decrement of a ref property are not supported
       19 |       c.Ref++;
                  ^^^^^^^
    -:20:7-16: The left side of <- is not a ref property.
       20 |       c.R <- n;
                  ^^^^^^^^^
    -:21:7-12: Postfix increment and decrement of a property are not supported
       21 |       c.W++;
                  ^^^^^
    -:22:9-12: Type error: expected int; got float
       22 |       ++c.F;
                    ^^^
    -:23:7-10: Type error: expected int; got float
       23 |       c.F %= 2;
                  ^^^
    -:24:7-18: Compound assignment to a property is not supported
       24 |       c.D += NULL;
                  ^^^^^^^^^^^
    |}]

let%expect_test "events" =
  v11_test
    {|
    delegate void handler();
    void on_event() {}
    class C {
    public:
      event handler Plain;
      event handler Auto { add; remove; }
      event handler Custom { add { d += value; } remove { d -= value; } }
      handler d;
      void fire() {
        Plain = &on_event;
        Plain();
        Auto();
        int n = Auto.Numof();
      }
    };
    void f(ref C c) {
      c.Plain += &on_event;
      c.Plain -= &on_event;
      c.Plain = &on_event;
      c.Plain();
      c.Auto += &on_event;
      c.Auto();
      c.Auto = &on_event;
      handler h = c.Auto;
      c.Custom();
      c.Auto *= 2;
    }
  |};
  [%expect
    {|
    -:20:7-26: No set accessor: Plain
       20 |       c.Plain = &on_event;
                  ^^^^^^^^^^^^^^^^^^^
    -:21:7-14: No get accessor: Plain
       21 |       c.Plain();
                  ^^^^^^^
    -:23:7-13: No get accessor: Auto
       23 |       c.Auto();
                  ^^^^^^
    -:24:7-25: No set accessor: Auto
       24 |       c.Auto = &on_event;
                  ^^^^^^^^^^^^^^^^^^
    -:25:19-25: No get accessor: Auto
       25 |       handler h = c.Auto;
                              ^^^^^^
    -:26:7-15: No get accessor: Custom
       26 |       c.Custom();
                  ^^^^^^^^
    -:27:7-18: No set accessor: Auto
       27 |       c.Auto *= 2;
                  ^^^^^^^^^^^
    |}]

let%expect_test "overload resolution" =
  v11_test
    {|
    struct S { int n; };
    void put(int n) {}
    void put(float x) {}
    void put(string s) {}
    void mix(int a, float b) {}
    void mix(float a, int b) {}
    void f(S s) {
      put(1);
      put(1.5);
      put("a");
      mix(1, 2.0);
      mix(1, 2);
      put(s);
      put();
    }
  |};
  [%expect
    {|
    -:13:7-16: Ambiguous call of mix
       13 |       mix(1, 2);
                  ^^^^^^^^^
    -:14:7-13: No matching overload of put
       14 |       put(s);
                  ^^^^^^
    -:15:7-12: No matching overload of put
       15 |       put();
                  ^^^^^
    |}]

let%expect_test "null conditional operators" =
  v11_test
    {|
    delegate void handler();
    struct S { int n; string s; ref S next; handler h; void M() {} };
    void take(ref int r) {}
    void f(ref S r, S v, int k, bool c) {
      int a = r?.n ?? 0;
      ref S x = r?.next?.next;
      r?.M();
      r?.n = 1;
      r?.next <- v;
      take(r?.n);
      bool none = r?.n === NULL;
      a = v?.n ?? 0;
      a = k ?? 0;
      a = r?.n ?? NULL;
      a = r?.n;
      a = (c ? r?.n : r?.n) ?? 0;
      a = r?.h.Numof() ?? 0;
      r?.h();
      take(r?.s);
    }
  |};
  [%expect
    {|
    -:13:11-12: the object of ?. cannot be null
       13 |       a = v?.n ?? 0;
                      ^
    -:14:11-12: the left operand of ?? cannot be null
       14 |       a = k ?? 0;
                      ^
    -:15:19-23: the default value of an option cannot be NULL
       15 |       a = r?.n ?? NULL;
                              ^^^^
    -:16:11-15: Type error: expected int; got option<int>
       16 |       a = r?.n;
                      ^^^^
    -:17:16-20: option<int> cannot be used here
       17 |       a = (c ? r?.n : r?.n) ?? 0;
                           ^^^^
    -:18:11-23: Numof cannot be called in a ?. chain
       18 |       a = r?.h.Numof() ?? 0;
                      ^^^^^^^^^^^^
    -:19:7-13: h cannot be called in a ?. chain
       19 |       r?.h();
                  ^^^^^^
    -:20:12-16: Type error: expected ref int; got option<string>
       20 |       take(r?.s);
                       ^^^^
    |}]

let%expect_test "lambda" =
  v11_test
    {|
    delegate int int_func();
    class C {
    public:
      int m;
      void M();
    };
    void C::M() {
      int local;
      int_func f = () => int { return m + local; };
      int_func g = () => int {
        int_func h = () => int { return local + undefined; };
        return 0;
      };
    }
    void f() {
      int n = (() => int { return 1; })();
      int_func g = () => int { return m; };
      int_func h = () => void {};
    }
  |};
  [%expect
    {|
    -:12:49-58: Undefined variable: undefined
       12 |         int_func h = () => int { return local + undefined; };
                                                            ^^^^^^^^^
    -:17:15-40: Type error: expected unknown_functype; got int()
       17 |       int n = (() => int { return 1; })();
                          ^^^^^^^^^^^^^^^^^^^^^^^^^
    -:18:39-40: Undefined variable: m
       18 |       int_func g = () => int { return m; };
                                                  ^
    -:19:20-33: Type error: expected int_func; got void()
       19 |       int_func h = () => void {};
                               ^^^^^^^^^^^^^
    |}]

let%expect_test "foreach and array literal" =
  v11_test
    {|
    struct S { int n; };
    int sum(ref array<int> a) { return 0; }
    void f(array<S> items, string s, ref array<int> r) {
      foreach (item, i : items) { item.n = i; }
      foreach_r (item : items) { item = i; }
      foreach (c : s) {}
      array<float> x = [1, 2.5];
      array<array<int> > grid = [[1, 2], [3]];
      sum([4, 5]);
      array<int> bad = [1, "a"];
      [1, 2];
      r <- [1, 2];
    }
  |};
  [%expect
    {|
    -:6:41-42: Undefined variable: i
        6 |       foreach_r (item : items) { item = i; }
                                                    ^
    -:7:20-21: Type error: expected array@void; got string
        7 |       foreach (c : s) {}
                               ^
    -:11:28-31: Type error: expected int; got string
       11 |       array<int> bad = [1, "a"];
                                       ^^^
    -:12:7-13: array expression not allowed here
       12 |       [1, 2];
                  ^^^^^^
    -:13:7-19: Not an lvalue: [(int)1, (int)2]
       13 |       r <- [1, 2];
                  ^^^^^^^^^^^^
    |}]

let%expect_test "methods of built-in types" =
  v11_test
    ~hlls:
      [
        ( "Array",
          {|
          void PushBack(ref array<hll_param> self, hll_param Value);
          ref hll_param At(ref array<hll_param> self, int Index);
          int Numof(ref array<hll_param> self);
          int Numof(ref array<hll_param> self, hll_func Func);
          array<ref hll_param> ShallowCopy(ref array<hll_param> self);
          |}
        );
      ]
    {|
    struct S { int n; };
    bool positive(int n) { return n > 0; }
    void f(array<S> items, array<int> numbers) {
      items.At(0).n = 1;
      numbers.At(0) = numbers.Numof(&positive);
      array<ref S> refs = items.ShallowCopy();
      numbers.PushBack("x");
      numbers.ShallowCopy();
      numbers.Numof(positive);
      numbers.NoSuch();
    }
  |};
  [%expect
    {|
    -:8:24-27: Type error: expected int; got string
        8 |       numbers.PushBack("x");
                                   ^^^
    -:9:7-28: ShallowCopy returns an array of ref int
        9 |       numbers.ShallowCopy();
                  ^^^^^^^^^^^^^^^^^^^^^
    -:10:21-29: Type error: expected hll_func; got bool(int)
       10 |       numbers.Numof(positive);
                                ^^^^^^^^
    -:11:7-21: Undefined variable: NoSuch
       11 |       numbers.NoSuch();
                  ^^^^^^^^^^^^^^
    |}]

let%expect_test "conversions without instructions" =
  v11_test
    {|
    delegate void handler();
    void on_event() {}
    class C { public: int n; };
    void f(float x, bool b, int n) {
      bool c = x;
      float y = b;
      y = x + b;
      n = b % 2;
      handler h = on_event;
      ref C r = new C(1);
    }
  |};
  [%expect
    {|
    -:6:16-17: Type error: expected bool; got float
        6 |       bool c = x;
                           ^
    -:7:17-18: Type error: expected float; got bool
        7 |       float y = b;
                            ^
    -:8:15-16: Type error: expected float; got bool
        8 |       y = x + b;
                          ^
    -:9:11-12: Type error: expected int; got bool
        9 |       n = b % 2;
                      ^
    -:10:19-27: Type error: expected handler; got void()
       10 |       handler h = on_event;
                              ^^^^^^^^
    -:11:17-25: new with arguments requires AIN version 12 or later
       11 |       ref C r = new C(1);
                            ^^^^^^^^
    |}]

let%expect_test "v11 rejects constructor with parameters" =
  v11_test {|
    class C { public: C(int n) {} };
  |};
  [%expect
    {|
    -:2:23-34: constructors with parameters require AIN version 12 or later
        2 |     class C { public: C(int n) {} };
                                  ^^^^^^^^^^^
    |}]

let%expect_test "interface values" =
  v12_test
    {|
    interface I { int Area(); };
    interface J { int Size(); };
    class C implements I { public: int w; int Area() { return w; } };
    class D { public: int n; };
    class M { public: ref I m; ref I P { get; set; } };
    ref I Self(ref C c) { return c; }
    void g(ref M mm, ref C c) {
      mm?.m <- c;
      mm?.P <- c;
      mm.P = c;
      mm?.m = c;
    }
    void f(ref I i, ref C c, D d, array<ref I> list) {
      ref I a = c;
      ref I b = NULL;
      a <- c;
      a <- i;
      list[0] <- c;
      int n = i.Area();
      bool same = a === i;
      a = i;
      list[0] = c;
      ref I e = d;
      a <- d;
      same = a == i;
      C x = i as C;
      ref C y = i as C;
      ref J j = i as J;
      ref I k = c as I;
      D z = c as D;
      var r = i as C;
      r.w = 1;
      r <- c;
      r = c;
      var t = c as I;
      var u = i as J;
      if (i is C v) { v.w = 2; }
      if (!(i is C p)) return;
      p.w = 4;
      if (c is I q) {}
      if (i as C !== NULL) {}
      (i as C)?.w = 3;
    }
  |};
  [%expect
    {|
    -:11:7-15: Use <- to assign to an interface reference.
       11 |       mm.P = c;
                  ^^^^^^^^
    -:12:7-16: Use <- to assign to an interface reference.
       12 |       mm?.m = c;
                  ^^^^^^^^^
    -:22:7-12: Use <- to assign to an interface reference.
       22 |       a = i;
                  ^^^^^
    -:23:7-18: Use <- to assign to an interface reference.
       23 |       list[0] = c;
                  ^^^^^^^^^^^
    -:24:17-18: Type error: expected ref I; got D
       24 |       ref I e = d;
                            ^
    -:25:12-13: Type error: expected ref I; got D
       25 |       a <- d;
                       ^
    -:26:14-15: Type error: expected int; got ref I
       26 |       same = a == i;
                         ^
    -:27:9-19: A class variable cannot hold an interface reference.
       27 |       C x = i as C;
                    ^^^^^^^^^^
    -:31:13-14: Type error: expected D; got C
       31 |       D z = c as D;
                        ^
    -:35:7-12: Use <- to assign to an interface reference.
       35 |       r = c;
                  ^^^^^
    -:36:15-16: The value cast to I must be an interface reference.
       36 |       var t = c as I;
                          ^
    -:41:11-12: The value cast to I must be an interface reference.
       41 |       if (c is I q) {}
                      ^
    |}]

let%expect_test "var declarations and is patterns" =
  v12_test
    {|
    interface I { int Area(); };
    class C implements I { public: int w; int Area() { return w; } };
    void f(ref I i) {
      if (i is C x) {} else { x.w = 1; }
      if (!(i is C y)) { y.w = 2; return; }
      y.w = 3;
    }
  |};
  [%expect
    {|
    -:5:31-32: Undefined variable: x
        5 |       if (i is C x) {} else { x.w = 1; }
                                          ^
    |}];
  v12_test
    {|
    interface I { int Area(); };
    class C implements I { public: int Area() { return 1; } };
    void f(ref C c) { var a = c; }
  |};
  [%expect
    {|
    -:4:31-32: The initializer of var a must be an 'as' cast.
        4 |     void f(ref C c) { var a = c; }
                                          ^
    |}];
  v12_test
    {|
    interface I { int Area(); };
    class C implements I { public: int Area() { return 1; } };
    void f(ref I i) { if (!(i is C c)) return; else {} }
  |};
  [%expect
    {|
    -:4:48-52: if (!(e is T x)) cannot have an else clause.
        4 |     void f(ref I i) { if (!(i is C c)) return; else {} }
                                                           ^^^^
    |}];
  let array_hll =
    [
      ( "Array",
        "void Alloc(ref array<hll_param> self, int n1, int n2, int n3, int n4);"
      );
    ]
  in
  v12_test ~hlls:array_hll
    {|
    interface I { int Area(); };
    class C implements I { public: int Area() { return 1; } };
    delegate ref C Maker(ref I i);
    void f(ref I i, Maker C) {
      var a = i as C;
      if (i is C c) {}
    }
  |};
  [%expect {| ok |}];
  v12_test ~hlls:array_hll
    {|
    interface I { int Area(); };
    class Box<T> implements I { public: T v; int Area() { return 1; } };
    void g<T>(ref I i) {
      var a = i as T;
      if (i is T b) {}
    }
    void f(ref I i) {
      var a = i as Box<int>;
      int n = (i as Box<int>)?.v ?? 0;
      if (i is Box<int> b) { n = b.v; }
      g<Box<int> >(i);
      g<ref Box<int> >(i);
    }
  |};
  [%expect {| ok |}];
  v12_test
    {|
    enum Kind { A };
    interface I { int Area(); };
    void f(ref I i) {
      var k = i as Kind;
      var k2 = 1 as Kind;
    }
  |};
  [%expect
    {|
    -:5:15-16: Type error: expected Kind; got ref I
        5 |       var k = i as Kind;
                          ^
    -:6:11-25: not a class or an interface
        6 |       var k2 = 1 as Kind;
                      ^^^^^^^^^^^^^^
    |}]

let%expect_test "interface types" =
  v12_test
    {|
      interface I { int Area(); };
      interface J { int Size(); };
      class Box<T> { public: ref T item; ref T P { get; set; preset {} } };
      class M { public: ref I P { get; set; preset {} } };
      DG_Func<ref I, int, void> g_dg;
      Box<I> g_box;
      Box<ref I> g_box2;
      ref array<ref I> F(ref array<ref I> a) { return a; }
      void f(ref I i) {
        var j = i as J;
        if (i is J k) {}
        if (!(i is J m)) return;
        m.Size();
      }
    |};
  [%expect {| ok |}];
  v12_test {|
      interface I { int Area(); };
      I g;
    |};
  [%expect
    {|
    -:3:7-8: The type of an interface reference is ref I.
        3 |       I g;
                  ^
    |}];
  v12_test
    {|
      interface I { int Area(); };
      void f(array<I> a) {}
    |};
  [%expect
    {|
    -:3:14-22: The type of an interface reference is ref I.
        3 |       void f(array<I> a) {}
                         ^^^^^^^^
    |}];
  v12_test
    {|
      interface I { int Area(); };
      class Box<T> { public: T item; };
      Box<I> g;
    |};
  [%expect
    {|
    -:3:30-31: The type of an interface reference is ref I.
        3 |       class Box<T> { public: T item; };
                                         ^
    |}]

let%expect_test "enum values" =
  v12_test
    {|
    enum Color { Red, Green, Blue };
    const int FIRST = Color::Red;
    void Put(int n) {}
    void Put(Color c) {}
    void f(int n, float x, ref Color rc) {
      Color c = Color::Green;
      c = n;
      c = x;
      c++;
      c += 1;
      int m = c + 1;
      m = c % 2;
      m = n % c;
      string s = "%d" % c;
      s = c.String();
      s = c.NoSuch();
      Color d = n as Color;
      Put(1 as Color);
      Put(Color::Red);
      d = Color::Parse("Red") ?? Color::Red;
      bool none = Color::Parse(1) === NULL;
      d = Color::Parse(n);
      array<Color> all = Color::GetList();
      Color e = Red;
      switch (c) { case Color::Blue: break; }
    }
  |};
  [%expect
    {|
    -:9:11-12: Type error: expected Color; got float
        9 |       c = x;
                      ^
    -:13:11-12: Type error: expected int; got Color
       13 |       m = c % 2;
                      ^
    -:17:11-19: Undefined variable: Color.NoSuch
       17 |       s = c.NoSuch();
                      ^^^^^^^^
    -:23:11-26: Type error: expected int; got option<Color>
       23 |       d = Color::Parse(n);
                      ^^^^^^^^^^^^^^^
    -:25:17-20: Undefined variable: Red
       25 |       Color e = Red;
                            ^^^
    |}]

let%expect_test "enum functions in a chain" =
  v12_test
    {|
    enum Color { Red };
    struct S { Color color; };
    string f(ref S r) { return r?.color.String() ?? ""; }
  |};
  [%expect
    {|
    -:4:32-49: String cannot be called in a ?. chain
        4 |     string f(ref S r) { return r?.color.String() ?? ""; }
                                           ^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "static methods" =
  v12_test
    {|
    class C {
    public:
      static int Twice(int n) { return n * 2; }
      static int Peek(ref C c) { return c.m_secret; }
      static int Get() { return m_secret; }
      static int Self() { this; return 0; }
      int Call() { return C::Twice(1) + Twice(2); }
    private:
      int m_secret;
    };
    void f(ref C c) {
      int n = C::Twice(1);
      n = c.Twice(1);
      n = c.m_secret;
    }
  |};
  [%expect
    {|
    -:6:33-41: Undefined variable: m_secret
        6 |       static int Get() { return m_secret; }
                                            ^^^^^^^^
    -:7:27-31: Undefined variable: this
        7 |       static int Self() { this; return 0; }
                                      ^^^^
    -:8:41-46: Undefined variable: Twice
        8 |       int Call() { return C::Twice(1) + Twice(2); }
                                                    ^^^^^
    -:14:11-18: Undefined variable: C.Twice
       14 |       n = c.Twice(1);
                      ^^^^^^^
    -:15:11-21: C::m_secret is not public
       15 |       n = c.m_secret;
                      ^^^^^^^^^^
    |}]

let%expect_test "constructor calls" =
  v12_test
    {|
    class Size {
    public:
      Size();
      Size(int w, int h);
      int m_w;
    };
    Size::Size() {}
    Size::Size(int w, int h) { m_w = w; }
    class Opt { public: Opt(int x = 1) {} };
    class Plain { public: int n; };
    void f() {
      ref Size a = new Size(1, 2);
      ref Size b = new Size;
      ref Size c = new Size("x");
      ref Opt d = new Opt();
      ref Opt e = new Opt;
      ref Plain p = new Plain();
      ref Plain q = new Plain(1);
      Size s = new Size(3, 4);
    }
  |};
  [%expect
    {|
    -:15:20-33: No matching overload of Size
       15 |       ref Size c = new Size("x");
                               ^^^^^^^^^^^^^
    -:17:19-26: Opt has no constructor without parameters
       17 |       ref Opt e = new Opt;
                              ^^^^^^^
    -:19:21-33: Wrong number of arguments to function Plain (expected 0; got 1)
       19 |       ref Plain q = new Plain(1);
                                ^^^^^^^^^^^^
    |}]

let%expect_test "function templates" =
  v12_test
    {|
    T Id<T>(T x) { return x; }
    T Max<T>(T a, T b) { return a; }
    T Max<T>(T a, T b, T c) { return a; }
    T Broken<T>(T x) { return x.NoSuchMethod(); }
    T Unused<T>(T x) { return x.NoSuchMethod(); }
    void g() {}
    class R {
    public:
      void Set<T>(T value);
      T Get<T>(T x) { return x; }
      static T Default<T>();
      void Use() { Set<int>(1); }
    };
    void R::Set<T>(T value) {}
    T R::Default<T>() { T x; return x; }
    void f(ref R r) {
      int n = Id<int>(1);
      string s = Id<string>("a");
      n = Max<int>(1, 2);
      n = Max<int>(1, 2, 3);
      r.Set<string>("a");
      n = r.Get<int>(2);
      n = R::Default<int>();
      n = Id(1);
      Id<int, int>(1);
      g<int>();
      Max<int>("a", "b");
      n = r.Default<int>();
      Broken<int>(1);
    }
  |};
  [%expect
    {|
    -:25:11-13: Type error: expected unknown_functype; got void
       25 |       n = Id(1);
                      ^^
    -:26:7-19: Id has no template with 2 type arguments
       26 |       Id<int, int>(1);
                  ^^^^^^^^^^^^
    -:27:7-13: not a template
       27 |       g<int>();
                  ^^^^^^
    -:28:7-25: No matching overload of Max
       28 |       Max<int>("a", "b");
                  ^^^^^^^^^^^^^^^^^^
    -:29:11-21: Undefined variable: R.Default
       29 |       n = r.Default<int>();
                      ^^^^^^^^^^
    -:5:31-45: Undefined variable: NoSuchMethod
        5 |     T Broken<T>(T x) { return x.NoSuchMethod(); }
                                          ^^^^^^^^^^^^^^
    |}]

let%expect_test "NULL" =
  v12_test
    {|
    interface I { int Area(); };
    struct S { int n; };
    enum Color { Red };
    void f(ref S r, ref I i) {
      S a = NULL;
      ref S b = NULL;
      ref I j = NULL;
      j <- NULL;
      bool none = Color::Parse(0) === NULL;
      none = i === NULL;
      none = NULL === i;
      Color c = Color::Parse(0) ?? NULL;
    }
  |};
  [%expect
    {|
    -:6:13-17: Type error: expected S; got null
        6 |       S a = NULL;
                        ^^^^
    -:12:14-24: Not an lvalue: NULL
       12 |       none = NULL === i;
                         ^^^^^^^^^^
    -:13:36-40: the default value of an option cannot be NULL
       13 |       Color c = Color::Parse(0) ?? NULL;
                                               ^^^^
    |}]

let%expect_test "ternary ref rules" =
  v12_test
    {|
    interface I { int Area(); };
    delegate void D();
    struct S { int n; };
    void take_ref_int(ref int x) {}
    void f(bool c, ref int ri1, ref int ri2, int x, ref string rs, string s,
           ref S ro, S o, ref array<int> ra, ref I i, D d) {
      // scalar ref & NULL
      ref int p1 = c ? ri1 : ri2;
      ref int p2 = c ? ri1 : x;
      ref int p3 = c ? x : ri1;
      ref int p4 = c ? ri1 : NULL;
      ref int p5 = c ? NULL : ri1;
      ref int p6 = c ? x : NULL;
      ref int p7 = c ? NULL : x;
      bool b1 = (c ? ri1 : NULL) === NULL;
      int v1 = c ? ri1 : ri2;
      int v2 = (c ? ri1 : x) + 1;
      int v3 = c ? ri1 : 0;
      int v4 = c ? 0 : ri1;
      take_ref_int(c ? ri1 : NULL);
      take_ref_int(c ? ri1 : 0);
      ref int bad1 = c ? ri1 : 0;
      ref int bad2 = c ? 1 : NULL;
      ref int bad3 = c ? NULL : 1;

      // string ref & NULL
      ref string ps1 = c ? rs : s;
      ref string ps2 = c ? rs : NULL;
      ref string ps3 = c ? s : NULL;
      string vs1 = (c ? rs : s) + "x";
      string vs2 = c ? rs : "x";
      ref string bad4 = c ? rs : "x";
      ref string bad5 = c ? "x" : NULL;

      // struct / array ref & NULL
      ref S po1 = c ? ro : o;
      ref S po2 = c ? o : NULL;
      int va = (c ? ra : ra)[0];

      // delegate & interface with NULL on either side
      D d1 = c ? d : NULL;
      D d2 = c ? NULL : d;
      ref I i1 = c ? i : NULL;
      ref I i2 = c ? NULL : i;
    }
  |};
  [%expect
    {|
    -:23:15-33: Not an lvalue: c ? ri1 : 0
       23 |       ref int bad1 = c ? ri1 : 0;
                          ^^^^^^^^^^^^^^^^^^
    -:24:30-34: Type error: expected int; got null
       24 |       ref int bad2 = c ? 1 : NULL;
                                         ^^^^
    -:25:33-34: Type error: expected null; got int
       25 |       ref int bad3 = c ? NULL : 1;
                                            ^
    -:33:18-37: Not an lvalue: c ? rs : "x"
       33 |       ref string bad4 = c ? rs : "x";
                             ^^^^^^^^^^^^^^^^^^^
    -:34:35-39: Type error: expected string; got null
       34 |       ref string bad5 = c ? "x" : NULL;
                                              ^^^^
    |}]
