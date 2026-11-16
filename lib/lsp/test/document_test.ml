open Base
open Common
open System4_lsp

let analyze ?(version = 4) source =
  let doc =
    Document.create
      (Jaf.create_context (Ain.create version 0))
      ~fname:"test.jaf" source
  in
  if List.is_empty doc.errors then Stdio.print_endline "ok"
  else
    List.iter doc.errors ~f:(fun (range, message) ->
        Stdio.printf "(%d, %d) - (%d, %d) %s\n" range.start.line
          range.start.character range.end_.line range.end_.character message)

let%expect_test "empty doc" =
  analyze {||};
  [%expect {| ok |}]

let%expect_test "empty function" =
  analyze {|
    void f() {}
  |};
  [%expect {| ok |}]

let%expect_test "syntax error" =
  analyze {|
    int c = ;
  |};
  [%expect {| (1, 12) - (1, 13) Syntax error. |}]

let%expect_test "undefined variable" =
  analyze {|
    int c = foo;
  |};
  [%expect {| (1, 12) - (1, 15) Undefined variable: foo |}]

let%expect_test "arity error" =
  analyze {|
    int c = system.Exit();
  |};
  [%expect
    {| (1, 12) - (1, 25) Wrong number of arguments to function Exit (expected 1; got 0) |}]

let%expect_test "not lvalue error" =
  analyze {|
    ref int c = 3;
  |};
  [%expect {| (1, 12) - (1, 17) Not an lvalue: 3 |}]

let%expect_test "undefined type error" =
  analyze {|
    undef_t c;
  |};
  [%expect {| (1, 4) - (1, 11) Undefined type: undef_t |}]

let%expect_test "type error" =
  analyze {|
    void f() { int x = "s"; }
  |};
  [%expect {| (1, 23) - (1, 26) Type error: expected int; got string |}]

let%expect_test "function call" =
  analyze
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
      }
    |};
  [%expect
    {|
    (18, 18) - (18, 19) Not an lvalue: 3
    (21, 20) - (21, 21) Not an lvalue: 3
    (22, 20) - (22, 21) Type error: expected ref float; got int
    (23, 20) - (23, 22) Type error: expected ref float; got ref int
    (25, 15) - (25, 23) Type error: expected func; got void(float)
    |}]

let%expect_test "return statement" =
  analyze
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
    (4, 15) - (4, 16) Type error: expected void; got int
    (7, 8) - (7, 15) Type error: expected int; got void
    (10, 15) - (10, 18) Type error: expected int; got string
    (19, 15) - (19, 17) Type error: expected ref int; got ref float
    (24, 15) - (24, 21) Type error: expected func; got int()
    |}]

let%expect_test "variable declarations" =
  analyze {|
      ref int ri = NULL;       // ok
    |};
  [%expect {| ok |}]

let%expect_test "class declarations" =
  analyze {|
      class C {
        C(void);
        ~C();
      };
    |};
  [%expect {| ok |}]

let print_errors (doc : Document.t) =
  if List.is_empty doc.errors then Stdio.print_endline "ok"
  else List.iter doc.errors ~f:(fun (_, message) -> Stdio.print_endline message)

let%expect_test "reparse method definition in another document" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let decls = "class C { public: void f(int a = 1); private: void g(); };" in
  let defs =
    "void C::f(int a) {} void C::g() {} void test() { C c; c.f(); c.g(); }"
  in
  print_errors (Document.create ctx ~fname:"decls.jaf" decls);
  let doc = Document.create ctx ~fname:"defs.jaf" defs in
  print_errors doc;
  print_errors (Document.create ctx ~fname:"defs.jaf" ~previous:doc defs);
  [%expect {|
    ok
    C::g is not public
    C::g is not public
    |}]

let%expect_test "reparse method definition before class" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let source =
    "void C::g() {} class C { private: void g(); }; void test() { C c; c.g(); }"
  in
  let doc = Document.create ctx ~fname:"test.jaf" source in
  let doc = Document.create ctx ~fname:"test.jaf" ~previous:doc source in
  print_errors doc;
  print_errors (Document.create ctx ~fname:"test.jaf" ~previous:doc source);
  [%expect {|
    C::g is not public
    C::g is not public
    |}]

let%expect_test "redeclare class after its methods are resolved" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let decls =
    "struct S { int i; }; class C { public: void f(S s, int a = 1); };"
  in
  let defs = "void C::f(S s, int a) {} void test() { C c; S s; c.f(s); }" in
  let decls_doc = Document.create ctx ~fname:"decls.jaf" decls in
  let defs_doc = Document.create ctx ~fname:"defs.jaf" defs in
  print_errors defs_doc;
  let decls_doc =
    Document.create ctx ~fname:"decls.jaf" ~previous:decls_doc decls
  in
  print_errors decls_doc;
  print_errors (Document.create ctx ~fname:"defs.jaf" ~previous:defs_doc defs);
  [%expect {|
    ok
    ok
    ok
    |}]

let%expect_test "removed declarations are unregistered" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let source = "void test() { f(g); }" in
  let lib = Document.create ctx ~fname:"lib.jaf" "int g; void f(int x) {}" in
  let user = Document.create ctx ~fname:"user.jaf" source in
  print_errors user;
  let lib = Document.create ctx ~fname:"lib.jaf" ~previous:lib "int g;" in
  let user = Document.create ctx ~fname:"user.jaf" ~previous:user source in
  print_errors user;
  Document.create ctx ~fname:"lib.jaf" ~previous:lib "void f(int x) {}"
  |> ignore;
  print_errors (Document.create ctx ~fname:"user.jaf" ~previous:user source);
  [%expect {|
    ok
    Undefined variable: f
    Undefined variable: g
    |}]

let%expect_test "syntax error keeps the previous declarations" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let doc = Document.create ctx ~fname:"lib.jaf" "void f() {}" in
  let doc = Document.create ctx ~fname:"lib.jaf" ~previous:doc "void f() {" in
  print_errors doc;
  print_errors (Document.create ctx ~fname:"user.jaf" "void test() { f(); }");
  print_errors
    (Document.create ctx ~fname:"lib.jaf" ~previous:doc "void f() {}");
  [%expect {|
    Syntax error.
    ok
    ok
    |}]

let%expect_test "registration error does not stop other declarations" =
  let ctx = Jaf.create_context (Ain.create 4 0) in
  let source = "int g; int g; void f() {} void f() {} void h() { f(); }" in
  let doc = Document.create ctx ~fname:"test.jaf" source in
  print_errors doc;
  print_errors (Document.create ctx ~fname:"test.jaf" ~previous:doc source);
  [%expect
    {|
    duplicate global definition
    Duplicate function definition
    duplicate global definition
    Duplicate function definition
    |}]

let%expect_test "global declaration replaces a predefined constant" =
  let predefined =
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
      ]
  in
  let ctx = Jaf.create_context ~constants:predefined (Ain.create 4 0) in
  let print_type () =
    let v = Hashtbl.find_exn ctx.globals "true" in
    Stdio.print_endline (Jaf.jaf_type_to_string v.type_spec.ty)
  in
  let create = Document.create ctx ~fname:"consts.jaf" ~predefined in
  print_type ();
  let doc = create "const int true = 1;" in
  print_errors doc;
  print_type ();
  let doc = create ~previous:doc "const int true = 1;" in
  print_errors doc;
  print_type ();
  create ~previous:doc "" |> ignore;
  print_type ();
  [%expect {|
    bool
    ok
    int
    ok
    int
    bool
    |}]

let%expect_test "RefAssign operator" =
  analyze
    {|
      struct S { int i; ref int ri; void f(ref S other); };
      ref int ref_val() { return NULL; }
      ref S ref_S() { return NULL; }
      int g_i;
      ref int g_ri;
      void S::f(ref S other) {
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
        s.ri <- ra;       // ok
        s.i <- ra;        // error: lhs is not a reference
        other <- this;    // ok
        this <- other;    // error: lhs is not a reference
        g_ri <- ra;       // ok
        g_i <- ra;        // error: lhs is not a reference
        3 <- NULL;    // error: lhs is not a reference
        undefined <- ra;  // error: undefined is not defined
      }
    |};
  [%expect
    {|
    (12, 8) - (12, 9) Type error: expected ref int; got int
    (13, 8) - (13, 12) Type error: expected ref int; got null
    (16, 14) - (16, 21) Type error: expected ref int; got ref S
    (17, 8) - (17, 16) Not an lvalue: 3
    (18, 8) - (18, 17) Type error: expected ref int; got ref int
    (20, 8) - (20, 11) Type error: expected ref int; got int
    (22, 8) - (22, 12) Type error: expected ref S; got S
    (24, 8) - (24, 11) Type error: expected ref int; got int
    (25, 8) - (25, 9) Type error: expected ref null; got int
    (26, 8) - (26, 17) Undefined variable: undefined
    |}]

let%expect_test "RefEqual operator" =
  analyze
    {|
      struct S { int i; ref int ri; void f(ref S other); };
      ref int ref_int() { return NULL; }
      ref S ref_S() { return NULL; }
      int g_i;
      ref int g_ri;
      void S::f(ref S other) {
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
        s.ri === ra;       // ok
        s.i === ra;        // error: lhs is not a reference
        other === this;    // ok
        this === other;    // error: lhs is not a reference
        ref_S() === this;  // ok
        ref_S() === NULL;  // ok
        g_ri === ra;       // ok
        g_i === ra;        // error: lhs is not a reference
        3 === NULL;    // error: lhs is not a reference
        undefined === ra;  // error: undefined is not defined
      }
    |};
  [%expect
    {|
    (12, 8) - (12, 9) Type error: expected ref int; got int
    (13, 8) - (13, 19) Not an lvalue: NULL
    (16, 15) - (16, 22) Type error: expected ref int; got ref S
    (17, 20) - (17, 22) Type error: expected ref S; got ref int
    (18, 8) - (18, 16) Not an lvalue: 3
    (21, 8) - (21, 11) Type error: expected ref int; got int
    (23, 8) - (23, 22) Not an lvalue: this
    (27, 8) - (27, 11) Type error: expected ref int; got int
    (28, 8) - (28, 18) Not an lvalue: 3
    (29, 8) - (29, 17) Undefined variable: undefined
    |}]

let%expect_test "label_is_a_statement" =
  analyze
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

let%expect_test "member initializers in the declaration" =
  analyze ~version:12
    {|
      class C {
      public:
        int width = 640;
        int height = width * 3 / 4;
        int area = this.Area();
        ref C self = this;
        int bad = m_undefined;
        int Area() { return width * height; }
      };
    |};
  [%expect {| (7, 18) - (7, 29) Undefined variable: m_undefined |}]

let%expect_test "lambda in a member initializer belongs to the class" =
  analyze ~version:12
    {|
      delegate void D();
      class C {
      public:
        D d = () => void { this.F(); };
        void F() {}
      };
    |};
  [%expect {| ok |}]

let%expect_test "class converts to an interface of another document" =
  let ctx = Jaf.create_context (Ain.create 12 0) in
  let iface = "interface I { void F(); };" in
  let cls = "class C implements I { public: void F() {} };" in
  let user = "void test() { C c; I i = c; }" in
  let iface_doc = Document.create ctx ~fname:"i.jaf" iface in
  let cls_doc = Document.create ctx ~fname:"c.jaf" cls in
  let user_doc = Document.create ctx ~fname:"user.jaf" user in
  print_errors user_doc;
  Document.create ctx ~fname:"i.jaf" ~previous:iface_doc iface |> ignore;
  Document.create ctx ~fname:"c.jaf" ~previous:cls_doc cls |> ignore;
  print_errors (Document.create ctx ~fname:"user.jaf" ~previous:user_doc user);
  [%expect {|
    ok
    ok
    |}]

let%expect_test "method definition with an instance in its signature" =
  let ctx = Jaf.create_context (Ain.create 12 0) in
  let decls =
    "class Pair<A, B> { public: A a; B b; };\n\
     class C { public: void f(ref array<Pair<int, string> > l); };"
  in
  let defs = "void C::f(ref array<Pair<int, string> > l) {}" in
  print_errors (Document.create ctx ~fname:"decls.jaf" decls);
  let doc = Document.create ctx ~fname:"defs.jaf" defs in
  print_errors doc;
  print_errors (Document.create ctx ~fname:"defs.jaf" ~previous:doc defs);
  [%expect {|
    ok
    ok
    ok
    |}]

let%expect_test "changed class template remakes its instances" =
  let ctx = Jaf.create_context (Ain.create 12 0) in
  let user = "void test() { Box<int> b; b.value = 1; }" in
  let lib =
    Document.create ctx ~fname:"lib.jaf" "class Box<T> { public: T value; };"
  in
  let user_doc = Document.create ctx ~fname:"user.jaf" user in
  print_errors user_doc;
  let lib =
    Document.create ctx ~fname:"lib.jaf" ~previous:lib
      "class Box<T> { public: T item; };"
  in
  print_errors lib;
  let user_doc =
    Document.create ctx ~fname:"user.jaf" ~previous:user_doc user
  in
  print_errors user_doc;
  let lib = Document.create ctx ~fname:"lib.jaf" ~previous:lib "" in
  print_errors lib;
  let user_doc =
    Document.create ctx ~fname:"user.jaf" ~previous:user_doc user
  in
  print_errors user_doc;
  Document.create ctx ~fname:"lib.jaf" ~previous:lib
    "class Box<T> { public: T value; };"
  |> print_errors;
  print_errors (Document.create ctx ~fname:"user.jaf" ~previous:user_doc user);
  [%expect
    {|
    ok
    ok
    Undefined variable: Box<int>.value
    ok
    Undefined template: Box
    ok
    ok
    |}]

let%expect_test "changed function template remakes its instances" =
  let ctx = Jaf.create_context (Ain.create 12 0) in
  let user = "void test() { int i = Id<int>(1); }" in
  let lib = Document.create ctx ~fname:"lib.jaf" "T Id<T>(T x) { return x; }" in
  let user_doc = Document.create ctx ~fname:"user.jaf" user in
  print_errors user_doc;
  let lib =
    Document.create ctx ~fname:"lib.jaf" ~previous:lib
      "T Id<T>(T x) { return x; }"
  in
  print_errors lib;
  let user_doc =
    Document.create ctx ~fname:"user.jaf" ~previous:user_doc user
  in
  print_errors user_doc;
  Document.create ctx ~fname:"lib.jaf" ~previous:lib
    "T Id<T>(T x, T y) { return x; }"
  |> print_errors;
  print_errors (Document.create ctx ~fname:"user.jaf" ~previous:user_doc user);
  [%expect
    {|
    ok
    ok
    ok
    ok
    Wrong number of arguments to function Id<int> (expected 2; got 1)
    |}]
