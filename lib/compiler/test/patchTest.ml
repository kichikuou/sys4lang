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
open Compiler

let printf = Stdio.printf
let sprintf = Printf.sprintf
let is_hll name = String.is_suffix name ~suffix:".hll"
let import_name name = Stdlib.Filename.chop_extension name

let build ?(version = (4, 0)) ?debug_info files =
  let major, minor = version in
  let ctx = Jaf.create_context (Ain.create major minor) in
  let sources =
    List.map files ~f:(fun (name, _) ->
        if is_hll name then Pje.Hll (name, import_name name) else Pje.Jaf name)
  in
  let debug_info = Option.value debug_info ~default:(DebugInfo.create ()) in
  Compile.compile ctx sources debug_info (fun name ->
      List.Assoc.find_exn files ~equal:String.equal name);
  ctx.ain

let print_code ain ~from =
  let dasm = Dasm.create ain in
  while not (Dasm.eof dasm) do
    (if Dasm.addr dasm >= from then
       let opcode = Bytecode.opcode_of_int (Dasm.opcode dasm) in
       let args =
         List.map2_exn (Dasm.argument_types dasm) (Dasm.arguments dasm)
           ~f:(CompileTest.arg_to_string dasm ain)
       in
       printf "%03d: %s %s\n" (Dasm.addr dasm)
         (Bytecode.string_of_opcode opcode)
         (String.concat ~sep:", " args));
    Dasm.next dasm
  done

let patch ?(targets = []) ?(globals = false) ?(keep_crc = false)
    ?(selected = []) ?(extras = []) ?debug_info ?minor_version ?(quiet = false)
    base project =
  let pje = Pje.default_pje "test.pje" Pje.UTF8 in
  pje.ain_version <- Ain.version base;
  pje.ain_minor_version <-
    Option.value minor_version ~default:(Ain.minor_version base);
  let source origin (name, _) =
    Patch.
      {
        path = name;
        debug_path = name;
        origin;
        kind = (if is_hll name then `Hll (import_name name) else `Jaf);
      }
  in
  let sources =
    List.map project ~f:(fun f ->
        source
          (if List.mem selected (fst f) ~equal:String.equal then
             `Project_selected
           else `Project)
          f)
    @ List.map extras ~f:(source `Extra)
  in
  let files = project @ extras in
  let start = Ain.code_size base in
  try
    Patch.apply ~base ~pje ~sources ~targets ~globals ~keep_crc
      ~read_file:(fun s ->
        List.Assoc.find_exn files ~equal:String.equal s.Patch.path)
      ~debug_info;
    if not quiet then print_code base ~from:start
  with CompileError.Compile_error e ->
    CompileError.print_error e (List.Assoc.find files ~equal:String.equal)

let type_to_string ain (t : Ain.Type.t) =
  match t with
  | Struct i -> (Ain.get_struct_by_index ain i).name
  | _ -> Ain.Type.to_string t

let vars_to_string ain (vars : Ain.Variable.t list) =
  String.concat ~sep:", "
    (List.map vars ~f:(fun v -> type_to_string ain v.value_type ^ " " ^ v.name))

let print_function ain name =
  match Ain.get_function ain name with
  | None -> printf "%s: none\n" name
  | Some f ->
      printf "%d %s: address=%d nr_args=%d vars=[%s]\n" f.index f.name f.address
        f.nr_args
        (vars_to_string ain f.vars)

let print_struct ain name =
  match Ain.get_struct ain name with
  | None -> printf "%s: none\n" name
  | Some s ->
      let fname i =
        if i < 0 then "-" else (Ain.get_function_by_index ain i).name
      in
      printf "%d %s: members=[%s] constructor=%s destructor=%s\n" s.index s.name
        (vars_to_string ain s.members)
        (fname s.constructor) (fname s.destructor)

let print_globals ain =
  Ain.global_iter ain ~f:(fun g ->
      let initval =
        match g.variable.initval with
        | None -> ""
        | Some (Int i) -> sprintf " = %ld" i
        | Some (Float f) -> sprintf " = %f" f
        | Some (String s) -> sprintf " = \"%s\"" s
        | Some Void -> " = void"
      in
      let group =
        if Ain.version ain >= 5 && g.group_index >= 0 then
          Ain.get_global_group_name ain g.group_index ^ "."
        else ""
      in
      printf "%d %s%s %s%s\n" g.variable.index group
        (type_to_string ain g.variable.value_type)
        g.variable.name initval)

let base_src =
  {|
int g_score = 1;

int calc(int value) {
    return value * 2;
}

class Counter {
public:
    int value;
    Counter();
    int scaled(int factor);
};

Counter::Counter() {
    value = 1;
}

int Counter::scaled(int factor) {
    return value * factor;
}

int main() {
    return calc(g_score);
}
|}

let base () = build [ ("base.jaf", base_src) ]
let edit ~pattern ~with_ = String.substr_replace_first base_src ~pattern ~with_

let%expect_test "replace a function by name" =
  let ain = base () in
  let nr_functions = Ain.nr_functions ain in
  let project =
    [
      ("base.jaf", edit ~pattern:"return value * 2;" ~with_:"return value * 3;");
    ]
  in
  patch ain project ~targets:[ "calc" ];
  print_function ain "calc";
  printf "functions: %d -> %d\n" nr_functions (Ain.nr_functions ain);
  [%expect
    {|
    166: FUNC calc
    172: SH_LOCALREF value
    178: PUSH 3
    184: MUL
    186: RETURN
    188: PUSH 0
    194: RETURN
    196: ENDFUNC calc
    1 calc: address=172 nr_args=1 vars=[int value]
    functions: 6 -> 6
    |}]

let%expect_test "add a function and rename parameters with --source" =
  let ain = base () in
  let fixes =
    {|
int calc(int renamed) {
    return adjust(renamed);
}

int adjust(int value) {
    return value * 2;
}
|}
  in
  patch ain [ ("base.jaf", base_src) ] ~extras:[ ("fixes.jaf", fixes) ];
  print_function ain "calc";
  print_function ain "adjust";
  [%expect
    {|
    166: FUNC calc
    172: SH_LOCALREF renamed
    178: CALLFUNC adjust
    184: RETURN
    186: PUSH 0
    192: RETURN
    194: ENDFUNC calc
    200: FUNC adjust
    206: SH_LOCALREF value
    212: PUSH 2
    218: MUL
    220: RETURN
    222: PUSH 0
    228: RETURN
    230: ENDFUNC adjust
    1 calc: address=172 nr_args=1 vars=[int renamed]
    6 adjust: address=206 nr_args=1 vars=[int value]
    |}]

let%expect_test "--keep-crc keeps the CRC of replaced functions" =
  let crc ain name = (Option.value_exn (Ain.get_function ain name)).crc in
  let project =
    [
      ("base.jaf", edit ~pattern:"return value * 2;" ~with_:"return value - 2;");
    ]
  in
  let ain = base () in
  let original = crc ain "calc" in
  patch ain project ~targets:[ "calc" ] ~quiet:true;
  printf "default: %b\n" (Int32.equal original (crc ain "calc"));
  let ain = base () in
  patch ain project ~targets:[ "calc" ] ~keep_crc:true ~quiet:true;
  printf "keep_crc: %b\n" (Int32.equal original (crc ain "calc"));
  [%expect {|
    default: false
    keep_crc: true
    |}]

let%expect_test "signature mismatch" =
  let ain = base () in
  let fixes = {|
float calc(int value) {
    return 1.0;
}
|} in
  patch ain [ ("base.jaf", base_src) ] ~extras:[ ("fixes.jaf", fixes) ];
  [%expect
    {|
    fixes.jaf:2:1-4:2: Signature of calc does not match the base AIN
        2 | float calc(int value) {
        3 |     return 1.0;
        4 | }
    |}]

let%expect_test "--source bodies take priority over the project" =
  let ain = base () in
  let project =
    [ ("base.jaf", edit ~pattern:"return value * 2;" ~with_:"return 100;") ]
  in
  let fixes = {|
int calc(int value) {
    return 200;
}
|} in
  patch ain project ~targets:[ "calc" ] ~extras:[ ("fixes.jaf", fixes) ];
  [%expect
    {|
    166: FUNC calc
    172: PUSH 200
    178: RETURN
    180: PUSH 0
    186: RETURN
    188: ENDFUNC calc
    |}]

let%expect_test "same function in two --source files" =
  let ain = base () in
  let fix = {|
int calc(int value) {
    return 200;
}
|} in
  patch ain
    [ ("base.jaf", base_src) ]
    ~extras:[ ("a.jaf", fix); ("b.jaf", fix) ];
  [%expect {| Function calc is defined in both a.jaf and b.jaf |}]

let%expect_test "same function in two project files" =
  let ain = base () in
  let dup = {|
int calc(int value) {
    return 200;
}
|} in
  patch ain [ ("base.jaf", base_src); ("dup.jaf", dup) ] ~targets:[ "main" ];
  [%expect {| Function calc is defined in both base.jaf and dup.jaf |}]

let%expect_test "--source replaces a method defined in the class" =
  let ain = base () in
  let project =
    [
      ( "base.jaf",
        edit ~pattern:"int scaled(int factor);"
          ~with_:"int scaled(int factor) { return 0; }"
        |> String.substr_replace_first
             ~pattern:
               "int Counter::scaled(int factor) {\n\
               \    return value * factor;\n\
                }"
             ~with_:"" );
    ]
  in
  let fixes = {|
int Counter::scaled(int factor) {
    return factor;
}
|} in
  patch ain project ~extras:[ ("fixes.jaf", fixes) ];
  [%expect
    {|
    166: FUNC Counter@scaled
    172: SH_LOCALREF factor
    178: RETURN
    180: PUSH 0
    186: RETURN
    |}]

let%expect_test "project file selected with --source" =
  let ain = base () in
  let project =
    [
      ("base.jaf", base_src);
      ("extra.jaf", {|
int calc2(int value) {
    return calc(value) + 1;
}
|});
    ]
  in
  patch ain project ~selected:[ "extra.jaf" ];
  print_function ain "calc2";
  [%expect
    {|
    166: FUNC calc2
    172: SH_LOCALREF value
    178: CALLFUNC calc
    184: PUSH 1
    190: ADD
    192: RETURN
    194: PUSH 0
    200: RETURN
    202: ENDFUNC calc2
    6 calc2: address=172 nr_args=1 vars=[int value]
    |}]

let%expect_test "replace a class with --source" =
  let ain = base () in
  let fixes =
    {|
class Counter {
public:
    int value;
    int step;
    Counter();
    int scaled(int factor);
    void advance();
};

void Counter::advance()
{
    value += step;
}

int g_score = 10;
|}
  in
  patch ain [ ("base.jaf", base_src) ] ~extras:[ ("fixes.jaf", fixes) ];
  print_struct ain "Counter";
  print_function ain "Counter@advance";
  print_globals ain;
  [%expect
    {|
    166: FUNC Counter@advance
    172: PUSHSTRUCTPAGE
    174: PUSH 0
    180: SH_STRUCTREF 1
    186: PLUSA
    188: POP
    190: RETURN
    192: FUNC Counter@2
    198: RETURN
    200: ENDFUNC Counter@2
    0 Counter: members=[int value, int step] constructor=Counter@0 destructor=-
    6 Counter@advance: address=172 nr_args=0 vars=[]
    0 int g_score = 10
    |}]

let%expect_test "replaced class must keep base members and constructor" =
  let ain = base () in
  patch ain
    [ ("base.jaf", base_src) ]
    ~extras:
      [
        ( "fixes.jaf",
          {|
class Counter {
public:
    int step;
    Counter();
};
|} );
      ];
  let ain = base () in
  patch ain
    [ ("base.jaf", base_src) ]
    ~extras:
      [
        ( "fixes.jaf",
          {|
class Counter {
public:
    int value;
    int scaled(int factor);
};
|}
        );
      ];
  [%expect
    {|
    fixes.jaf:2:1-6:3: Existing members of Counter must keep their name, type, and order
        2 | class Counter {
        3 | public:
        4 |     int step;
        5 |     Counter();
        6 | };
    fixes.jaf:2:1-6:3: Constructor of Counter cannot be removed
        2 | class Counter {
        3 | public:
        4 |     int value;
        5 |     int scaled(int factor);
        6 | };
    |}]

let%expect_test "project definitions of methods missing from a replaced class" =
  let ain = base () in
  let fixes = {|
class Counter {
public:
    int value;
    Counter();
};
|} in
  patch ain [ ("base.jaf", base_src) ] ~extras:[ ("fixes.jaf", fixes) ];
  [%expect
    {|
    166: FUNC Counter@2
    172: RETURN
    174: ENDFUNC Counter@2
    |}];
  let ain = base () in
  patch ain
    [ ("base.jaf", base_src) ]
    ~targets:[ "Counter::scaled" ]
    ~extras:[ ("fixes.jaf", fixes) ];
  [%expect
    {|
    base.jaf:19:1-21:2: scaled is not declared in class Counter
       19 | int Counter::scaled(int factor) {
       20 |     return value * factor;
       21 | }
    |}]

let%expect_test "select a project method of a replaced class" =
  let ain = base () in
  let fixes =
    {|
class Counter {
public:
    int value;
    Counter();
    int scaled(int factor);
};
|}
  in
  patch ain
    [ ("base.jaf", base_src) ]
    ~targets:[ "Counter::scaled" ]
    ~extras:[ ("fixes.jaf", fixes) ]
    ~quiet:true;
  print_function ain "Counter@scaled";
  [%expect {| 3 Counter@scaled: address=172 nr_args=1 vars=[int factor] |}]

let%expect_test "replace globals with --source" =
  let src =
    {|
int a, b;
globalgroup G { int c = 1; }
int main() { return a + b + c; }
|}
  in
  let ain = build ~version:(6, 0) [ ("base.jaf", src) ] in
  patch ain [ ("base.jaf", src) ] ~extras:[ ("fixes.jaf", "int b = 5;") ];
  print_globals ain;
  [%expect {|
    0 int a
    1 int b = 5
    2 G.int c = 1
    |}];
  patch ain [ ("base.jaf", src) ] ~extras:[ ("fixes.jaf", "int c = 2;") ];
  [%expect
    {|
    fixes.jaf:1:5-10: Global c must be declared in the same group as in the project
        1 | int c = 2;
                ^^^^^
    |}]

let%expect_test "duplicate declarations in --source files" =
  let src = {|
int a;
class C { int x; };
int main() { return a; }
|} in
  let ain = build [ ("base.jaf", src) ] in
  patch ain
    [ ("base.jaf", src) ]
    ~extras:[ ("fix1.jaf", "int a = 1;"); ("fix2.jaf", "int a = 2;") ];
  patch ain
    [ ("base.jaf", src) ]
    ~extras:
      [
        ("fix1.jaf", "class C { int x; };"); ("fix2.jaf", "class C { int x; };");
      ];
  [%expect
    {|
    fix2.jaf:1:5-10: duplicate global definition
        1 | int a = 2;
                ^^^^^
    fix2.jaf:1:1-20: C is already declared
        1 | class C { int x; };
            ^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "methods" =
  let ain = base () in
  let project =
    [
      ( "base.jaf",
        edit ~pattern:"return value * factor;" ~with_:"return value + factor;"
        ^ {|
void Counter::reset() {
    value = 0;
}
|} );
    ]
  in
  patch ain project ~targets:[ "Counter::scaled" ] ~quiet:true;
  print_function ain "Counter@scaled";
  patch ain project ~targets:[ "Counter::reset" ];
  [%expect
    {|
    3 Counter@scaled: address=172 nr_args=1 vars=[int factor]
    base.jaf:27:1-29:2: reset is not declared in class Counter
       27 | void Counter::reset() {
       28 |     value = 0;
       29 | }
    |}]

let%expect_test "add a constructor and a destructor" =
  let src = {|
class Buffer {
public:
    array@int values[16];
};
|} in
  let ain = build [ ("base.jaf", src) ] in
  print_struct ain "Buffer";
  let project =
    [
      ( "base.jaf",
        {|
class Buffer {
public:
    array@int values[16];
    int size;
    Buffer();
    ~Buffer();
};
Buffer::Buffer() { size = 16; }
Buffer::~Buffer() { size = 0; }
|}
      );
    ]
  in
  patch ain project ~targets:[ "Buffer::Buffer" ];
  let ctor_only =
    [
      ( "base.jaf",
        {|
class Buffer {
public:
    array@int values[16];
    Buffer();
};
Buffer::Buffer() {}
|}
      );
    ]
  in
  patch ain ctor_only ~targets:[ "Buffer::Buffer" ];
  patch ain project ~targets:[ "Buffer"; "Buffer::Buffer"; "Buffer::~Buffer" ];
  print_struct ain "Buffer";
  [%expect
    {|
    0 Buffer: members=[array<int> values] constructor=Buffer@0 destructor=-
    base.jaf:2:1-8:3: New members of Buffer require selecting Buffer
        2 | class Buffer {
        3 | public:
        4 |     array@int values[16];
        5 |     int size;
        6 |     Buffer();
        7 |     ~Buffer();
        8 | };
    base.jaf:2:1-6:3: Buffer and Buffer::Buffer must be selected together
        2 | class Buffer {
        3 | public:
        4 |     array@int values[16];
        5 |     Buffer();
        6 | };
    048: FUNC Buffer@0
    054: PUSHSTRUCTPAGE
    056: CALLMETHOD Buffer@2
    062: PUSHSTRUCTPAGE
    064: PUSH 1
    070: PUSH 16
    076: ASSIGN
    078: POP
    080: RETURN
    082: FUNC Buffer@1
    088: PUSHSTRUCTPAGE
    090: PUSH 1
    096: PUSH 0
    102: ASSIGN
    104: POP
    106: RETURN
    108: FUNC Buffer@2
    114: PUSHSTRUCTPAGE
    116: PUSH 0
    122: PUSH 16
    128: PUSH 1
    134: A_ALLOC
    136: RETURN
    138: ENDFUNC Buffer@2
    0 Buffer: members=[array<int> values, int size] constructor=Buffer@0 destructor=Buffer@1
    |}]

let%expect_test "add types" =
  let ain = base () in
  let types =
    {|
struct Item {
    int value;
};

struct Container {
    Item item;
};

functype int Callback(ref Item item);
|}
  in
  patch ain [ ("base.jaf", base_src); ("types.jaf", types) ];
  patch ain
    [ ("base.jaf", base_src); ("types.jaf", types) ]
    ~targets:[ "Item"; "Container"; "Callback" ];
  print_struct ain "Item";
  print_struct ain "Container";
  [%expect
    {|
    No patch targets specified
    1 Item: members=[int value] constructor=- destructor=-
    2 Container: members=[Item item] constructor=- destructor=-
    |}];
  let ain = base () in
  patch ain
    [ ("base.jaf", base_src); ("types.jaf", types) ]
    ~targets:[ "Item"; "Callback" ];
  [%expect
    {|
    types.jaf:6:1-8:3: New struct Container must be selected
        6 | struct Container {
        7 |     Item item;
        8 | };
    |}]

let%expect_test "add a delegate" =
  let src = {|
int main() { return 0; }
|} in
  let ain = build ~version:(6, 10) [ ("base.jaf", src) ] in
  patch ain
    [ ("base.jaf", src) ]
    ~extras:[ ("fixes.jaf", "delegate void Handler(int x);") ];
  printf "%s\n" (Ain.get_delegate_by_index ain 0).name;
  [%expect {| Handler |}]

let%expect_test "add members and change array sizes" =
  let src = {|
class Buffer {
public:
    array@int values[16];
};
|} in
  let ain = build [ ("base.jaf", src) ] in
  let project =
    [
      ( "base.jaf",
        {|
class Buffer {
public:
    array@int values[32];
    int size;
};
|}
      );
    ]
  in
  patch ain project ~targets:[ "Buffer" ];
  print_struct ain "Buffer";
  [%expect
    {|
    048: FUNC Buffer@0
    054: PUSHSTRUCTPAGE
    056: PUSH 0
    062: PUSH 32
    068: PUSH 1
    074: A_ALLOC
    076: RETURN
    0 Buffer: members=[array<int> values, int size] constructor=Buffer@0 destructor=-
    |}];
  let project =
    [
      ( "base.jaf",
        {|
class Buffer {
public:
    int size;
    array@int values[16];
};
|}
      );
    ]
  in
  patch ain project ~targets:[ "Buffer" ];
  [%expect
    {|
    base.jaf:2:1-6:3: Existing members of Buffer must keep their name, type, and order
        2 | class Buffer {
        3 | public:
        4 |     int size;
        5 |     array@int values[16];
        6 | };
    |}]

let%expect_test "add globals" =
  let src = {|
int a = 1;
array@int arr[3];
|} in
  let ain = build ~version:(5, 0) [ ("base.jaf", src) ] in
  let project =
    [
      ( "base.jaf",
        {|
int a = 2;
array@int arr[4];
globalgroup G { string s = "x"; }
float f;
|}
      );
    ]
  in
  patch ain project ~globals:true;
  print_globals ain;
  [%expect
    {|
    054: FUNC 0
    060: PUSHGLOBALPAGE
    062: PUSH 1
    068: PUSH 4
    074: PUSH 1
    080: A_ALLOC
    082: RETURN
    084: ENDFUNC 0
    0 int a = 2
    1 array<int> arr
    2 G.string s = "x"
    3 float f
    |}];
  patch ain [ ("base.jaf", "int a; float f;") ] ~globals:true;
  patch ain [ ("base.jaf", src) ] ~targets:[ "a" ];
  [%expect
    {|
    base.jaf:1:14-15: Global f does not match the base AIN
        1 | int a; float f;
                         ^
    Globals cannot be selected by name; use --globals: a
    |}];
  let ain = build [ ("base.jaf", src) ] in
  patch ain [ ("base.jaf", src ^ "globalgroup G { int b; }") ] ~globals:true;
  [%expect
    {|
    base.jaf:4:1-25: Global groups require AIN version 5 or later
        4 | globalgroup G { int b; }
            ^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "references to declarations not in the base AIN" =
  let ain = base () in
  let project =
    [
      ( "base.jaf",
        edit ~pattern:"return value * 2;" ~with_:"return helper(value);"
        ^ {|
int helper(int x) { return x; }
|} );
    ]
  in
  patch ain project ~targets:[ "calc" ];
  [%expect
    {|
    base.jaf:5:12-18: Undefined variable: helper
    helper is declared in the project but is not in the base AIN. Select it to add it.
        5 |     return helper(value);
                       ^^^^^^
    |}]

let%expect_test "unselected changes to globals and members" =
  let ain = base () in
  let project =
    [
      ( "base.jaf",
        edit ~pattern:"return value * 2;" ~with_:"return value;"
        ^ "int g_new;\n" );
    ]
  in
  patch ain project ~targets:[ "calc" ];
  let project =
    [
      ( "base.jaf",
        edit ~pattern:"    int value;" ~with_:"    int value;\n    int extra;"
      );
    ]
  in
  patch ain project ~targets:[ "calc" ];
  let src = "int a;\nvoid f() {}\n" in
  let ain = build ~version:(5, 0) [ ("base.jaf", src) ] in
  patch ain [ ("base.jaf", src ^ "globalgroup G {}\n") ] ~targets:[ "f" ];
  patch ain [ ("base.jaf", "int b;\nvoid f() {}\n") ] ~targets:[ "f" ];
  patch ain [ ("base.jaf", "void f() {}\n") ] ~targets:[ "f" ];
  [%expect
    {|
    base.jaf:26:5-10: New global g_new requires --globals
       26 | int g_new;
                ^^^^^
    base.jaf:8:1-14:3: New members of Counter require selecting Counter
        8 | class Counter {
        9 | public:
       10 |     int value;
       11 |     int extra;
       12 |     Counter();
       13 |     int scaled(int factor);
       14 | };
    base.jaf:3:1-17: New global group G requires --globals
        3 | globalgroup G {}
            ^^^^^^^^^^^^^^^^
    base.jaf:1:5-6: Global b does not match the base AIN
        1 | int b;
                ^
    Existing globals must keep their name, type, order, and group
    |}]

let%expect_test "ain v8 builtin HLL functions" =
  let hll = {|
int Twice(ref int self);
|} in
  let src = {|
int main() { int i = 2; return i.Twice(); }
|} in
  let ain = build ~version:(8, 0) [ ("Int.hll", hll); ("base.jaf", src) ] in
  patch ain [ ("Int.hll", hll); ("base.jaf", src) ] ~targets:[ "main" ];
  patch ain
    [ ("Int.hll", "int Twice(int self);"); ("base.jaf", src) ]
    ~targets:[ "main" ];
  [%expect
    {|
    076: FUNC main
    082: PUSHLOCALPAGE
    084: PUSH 0
    090: PUSH 2
    096: ASSIGN
    098: POP
    100: PUSHLOCALPAGE
    102: PUSH 0
    108: CALLHLL library(0), library_function(0)
    118: RETURN
    120: PUSH 0
    126: RETURN
    128: ENDFUNC main
    Int.hll:1:11-19: first parameter must be of type ref int
        1 | int Twice(int self);
                      ^^^^^^^^
    |}]

let%expect_test "ain v8 default arguments" =
  let src =
    {|
int f(int a, int b = 2) { return a + b; }
class C {
public:
    int g(int x = 3);
};
int C::g(int x) { return x; }
int main() { C c; return f(1) + c.g(); }
|}
  in
  let ain = build ~version:(8, 0) [ ("base.jaf", src) ] in
  patch ain
    [ ("base.jaf", src) ]
    ~extras:
      [
        ( "fixes.jaf",
          {|
int f(int a, int b = 5) { return a * b; }
int C::g(int x) { return x * 2; }
|}
        );
      ]
    ~quiet:true;
  CompileTest.print_default_args ain;
  patch ain
    [ ("base.jaf", src) ]
    ~extras:[ ("fixes.jaf", "int f(int a, int b) { return a - b; }") ]
    ~quiet:true;
  CompileTest.print_default_args ain;
  [%expect {|
    f b = 5
    C@g x = 3
    C@g x = 3
    |}]

let%expect_test "ain v1 scenario labels" =
  let src =
    {|
void f() {}
#label() { f(); }
int main() { jump label; return 0; }
|}
  in
  let ain = build ~version:(1, 0) [ ("base.jaf", src) ] in
  patch ain [ ("base.jaf", src) ] ~targets:[ "f" ] ~quiet:true;
  patch ain [ ("base.jaf", src) ] ~targets:[ "label" ];
  patch ain [ ("base.jaf", src) ] ~targets:[ "main" ];
  [%expect
    {|
    base.jaf:3:1-18: Scenario labels cannot be patched in AIN version 1
        3 | #label() { f(); }
            ^^^^^^^^^^^^^^^^^
    base.jaf:4:14-25: Scenario labels cannot be patched in AIN version 1
        4 | int main() { jump label; return 0; }
                         ^^^^^^^^^^^
    |}]

let%expect_test "lambdas are always added" =
  let src =
    {|
delegate int D(int x);
int f() {
    D d = (int x) => int { return x + 1; };
    return d(1);
}
|}
  in
  let ain = build ~version:(6, 10) [ ("base.jaf", src) ] in
  let nr_functions = Ain.nr_functions ain in
  patch ain [ ("base.jaf", src) ] ~targets:[ "f" ] ~quiet:true;
  printf "functions: %d -> %d\n" nr_functions (Ain.nr_functions ain);
  [%expect {| functions: 3 -> 4 |}]

let%expect_test "strings reuse base numbers" =
  let src = {|
string f() { return "hello"; }
|} in
  let ain = build [ ("base.jaf", src) ] in
  let project =
    [ ("base.jaf", {|
string f() { return "hello" + "world"; }
|}) ]
  in
  patch ain project ~targets:[ "f" ];
  [%expect
    {|
    046: FUNC f
    052: S_PUSH "hello"
    058: S_PUSH "world"
    064: S_ADD
    066: RETURN
    068: S_PUSH ""
    074: RETURN
    076: ENDFUNC f
    |}];
  printf "%s\n" (Option.value_exn (Ain.get_string ain 1));
  [%expect {| hello |}]

let%expect_test "patch twice" =
  let ain = base () in
  let fixes =
    {|
int calc(int value) {
    return adjust(value);
}

int adjust(int value) {
    return value * 2;
}
|}
  in
  patch ain
    [ ("base.jaf", base_src) ]
    ~extras:[ ("fixes.jaf", fixes) ]
    ~quiet:true;
  let second = {|
int adjust(int value) {
    return value * 4;
}
|} in
  patch ain [ ("base.jaf", base_src) ] ~extras:[ ("second.jaf", second) ];
  print_function ain "adjust";
  [%expect
    {|
    236: FUNC adjust
    242: SH_LOCALREF value
    248: PUSH 4
    254: MUL
    256: RETURN
    258: PUSH 0
    264: RETURN
    266: ENDFUNC adjust
    6 adjust: address=242 nr_args=1 vars=[int value]
    |}]

let%expect_test "debug information" =
  let debug_info = DebugInfo.create () in
  let ain = build ~debug_info [ ("base.jaf", base_src) ] in
  let project =
    [
      ("base.jaf", edit ~pattern:"return value * 2;" ~with_:"return value * 3;");
    ]
  in
  let fixes = {|
int main() {
    return 0;
}
|} in
  patch ain project ~targets:[ "calc" ]
    ~extras:[ ("fixes.jaf", fixes) ]
    ~debug_info ~quiet:true;
  Stdio.print_endline (Yojson.Basic.to_string (DebugInfo.to_json debug_info));
  let ain = base () in
  patch ain project ~targets:[ "calc" ] ~debug_info;
  [%expect
    {|
    {"version":"alpha-1","sources":["base.jaf","base.jaf","fixes.jaf"],"mappings":[[6,0,5],[50,0,16],[76,0,20],[106,0,24],[172,1,5],[208,2,3]]}
    debug_info.json has mappings past the end of the base AIN code
    |}]

let%expect_test "errors" =
  let ain = base () in
  patch ain [ ("base.jaf", base_src) ] ~targets:[ "nothing" ];
  patch ain [ ("base.jaf", base_src) ] ~targets:[ "Counter::scaled2" ];
  patch ain
    [
      ( "base.jaf",
        base_src ^ "class C { public: const int MAX = 1; void f(); };" );
    ]
    ~targets:[ "C::MAX" ];
  patch ain
    [ ("base.jaf", base_src ^ "class C { public: void f(); };") ]
    ~targets:[ "C::f" ];
  patch (build ~version:(9, 0) []) [] ~globals:true;
  [%expect
    {|
    Unknown patch target: nothing
    Unknown patch target: Counter::scaled2
    Constants cannot be patch targets: C::MAX
    No definition of C::f found
    AIN version 9 is not supported
    |}]

let%expect_test "AIN minor version" =
  let src = {|
int main() { return 0; }
|} in
  let ain = build ~version:(6, 10) [ ("base.jaf", src) ] in
  patch ain [ ("base.jaf", src) ] ~targets:[ "main" ] ~minor_version:0;
  patch ain
    [ ("base.jaf", src) ]
    ~targets:[ "main" ] ~minor_version:20 ~quiet:true;
  printf "%d.%d\n" (Ain.version ain) (Ain.minor_version ain);
  [%expect
    {|
    _AINMINORVERSION 0 is lower than the base AIN version 6.10
    6.20
    |}]

let print_overloads ain name =
  Ain.function_iter ain ~f:(fun f ->
      if String.equal f.name name then
        printf "%d %s(%s): address=%d\n" f.index f.name
          (vars_to_string ain (List.take f.vars f.nr_args))
          f.address)

let v11_src =
  {|
class C {
public:
    int Count { get; set; }
    int Twice {
        get { return this.Count * 2; }
        set { this.Count = value / 2; }
    }
    void Add(int n);
    void Add(int n, int m);
};

void C::Add(int n) { this.Count = this.Count + n; }
void C::Add(int n, int m) { this.Add(n); this.Add(m); }

int f(int x) { return x; }
int f(string s) { return 0; }
|}

let%expect_test "ain v11 overloads" =
  let ain = build ~version:(11, 0) [ ("base.jaf", v11_src) ] in
  let nr_functions = Ain.nr_functions ain in
  printf "code: %d\n" (Ain.code_size ain);
  (* A function in a patch file replaces the overload with the same parameter
     types. *)
  patch ain
    [ ("base.jaf", v11_src) ]
    ~extras:[ ("fix.jaf", "int f(string s) { return 1; }") ]
    ~quiet:true;
  print_overloads ain "f";
  (* A name selects all overloads. *)
  patch ain [ ("base.jaf", v11_src) ] ~targets:[ "C::Add" ] ~quiet:true;
  print_overloads ain "C@Add";
  (* Other parameter types make a new overload. *)
  patch ain
    [ ("base.jaf", v11_src) ]
    ~extras:[ ("fix.jaf", "int f(float x) { return 2; }") ]
    ~quiet:true;
  print_overloads ain "f";
  printf "functions: %d -> %d\n" nr_functions (Ain.nr_functions ain);
  (* The return type must match. *)
  patch ain
    [ ("base.jaf", v11_src) ]
    ~extras:[ ("fix.jaf", "bool f(int x) { return true; }") ];
  [%expect
    {|
    code: 324
    7 f(int x): address=252
    8 f(string s): address=330
    5 C@Add(int n): address=358
    6 C@Add(int n, int m): address=410
    7 f(int x): address=252
    8 f(string s): address=330
    9 f(float x): address=466
    functions: 9 -> 10
    fix.jaf:1:1-31: Signature of f does not match the base AIN
        1 | bool f(int x) { return true; }
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "ain v11 property accessors" =
  let ain = build ~version:(11, 0) [ ("base.jaf", v11_src) ] in
  printf "code: %d\n" (Ain.code_size ain);
  (* A property name selects its accessors. *)
  patch ain [ ("base.jaf", v11_src) ] ~targets:[ "C::Count" ] ~quiet:true;
  print_overloads ain "C@Count::get";
  print_overloads ain "C@Count::set";
  (* An accessor is selected by its kind. *)
  patch ain [ ("base.jaf", v11_src) ] ~targets:[ "C::Twice::get" ] ~quiet:true;
  print_overloads ain "C@Twice::get";
  print_overloads ain "C@Twice::set";
  patch ain [ ("base.jaf", v11_src) ] ~targets:[ "C::Twice::add" ];
  [%expect
    {|
    code: 324
    1 C@Count::get(): address=330
    2 C@Count::set(int value): address=356
    3 C@Twice::get(): address=386
    4 C@Twice::set(int value): address=100
    Unknown patch target: C::Twice::add
    |}]

let%expect_test "ain v11 new properties and events" =
  let src =
    String.substr_replace_first v11_src ~pattern:"    void Add(int n);"
      ~with_:
        "    int Extra { get; set; }\n\
        \    int Half { get { return this.Count / 2; } }\n\
        \    event DG Done;\n\
        \    void Add(int n);"
    ^ "delegate void DG();"
  in
  let use =
    ( "use.jaf",
      "int g(ref C c) { c.Done += &h; return c.Extra + c.Half; }\nvoid h() {}"
    )
  in
  let project = [ ("base.jaf", src); use ] in
  let base () =
    build ~version:(11, 0) [ ("base.jaf", v11_src ^ "delegate void DG();") ]
  in
  (* The backing fields of an auto-implemented property and of an event without
     accessors are new members. *)
  patch (base ()) project ~targets:[ "g" ];
  (* New accessors must be selected. *)
  patch (base ()) project ~targets:[ "C"; "g"; "h" ];
  let ain = base () in
  let nr_functions = Ain.nr_functions ain in
  patch ain project
    ~targets:[ "C"; "C::Extra"; "C::Half"; "g"; "h" ]
    ~quiet:true;
  print_struct ain "C";
  printf "functions: %d -> %d\n" nr_functions (Ain.nr_functions ain);
  [%expect
    {|
    base.jaf:2:1-14:3: New members of C require selecting C
        2 | class C {
        3 | public:
        4 |     int Count { get; set; }
        5 |     int Twice {
        6 |         get { return this.Count * 2; }
        7 |         set { this.Count = value / 2; }
        8 |     }
        9 |     int Extra { get; set; }
       10 |     int Half { get { return this.Count / 2; } }
       11 |     event DG Done;
       12 |     void Add(int n);
       13 |     void Add(int n, int m);
       14 | };
    use.jaf:1:39-46: Undefined variable: C.Extra
    C::Extra is declared in the project but is not in the base AIN. Select it to add it.
        1 | int g(ref C c) { c.Done += &h; return c.Extra + c.Half; }
                                                  ^^^^^^^
    0 C: members=[int <Count>, int <Extra>, delegate<0> <Done>] constructor=- destructor=-
    functions: 9 -> 14
    |}]

let%expect_test "ain v11 lambdas" =
  let src =
    {|
delegate int D(int x);
int f(int a) {
    D d = (int x) => int { return x + a; };
    return d(1);
}
|}
  in
  let ain = build ~version:(11, 0) [ ("base.jaf", src) ] in
  let nr_functions = Ain.nr_functions ain in
  patch ain [ ("base.jaf", src) ] ~targets:[ "f" ] ~quiet:true;
  Ain.function_iter ain ~from:nr_functions ~f:(fun f ->
      printf "%d %s: is_closure=%b\n" f.index f.name f.is_closure);
  [%expect {| 3 <lambda : 2>: is_closure=true |}]

let%expect_test "ain v11 unknown delegate types" =
  let src =
    {|
delegate void D(int x);
class C {
public:
    D d;
};
void f(D d) {}
|}
  in
  let ain = build ~version:(11, 0) [ ("base.jaf", src) ] in
  let project =
    {|
delegate void D(int x);
class C {
public:
    unknown_delegate d;
};
void f(unknown_delegate d) {}
|}
  in
  let nr_functions = Ain.nr_functions ain in
  patch ain [ ("base.jaf", project) ] ~targets:[ "C"; "f" ] ~quiet:true;
  printf "functions: %d -> %d\n" nr_functions (Ain.nr_functions ain);
  [%expect {| functions: 2 -> 2 |}]

let%expect_test "ain v11 HLL overloads" =
  let hll = {|
int Abs(int x);
float Abs(float x);
|} in
  let src = {|
float g() { return Math.Abs(-1.5); }
|} in
  let ain = build ~version:(11, 0) [ ("Math.hll", hll); ("base.jaf", src) ] in
  (* A function binds to the base function with the same types. *)
  patch ain
    [
      ("Math.hll", "float Abs(float x);\nint Abs(int x);\n"); ("base.jaf", src);
    ]
    ~targets:[ "g" ];
  patch ain
    [ ("Math.hll", "int Abs(string x);\n"); ("base.jaf", src) ]
    ~targets:[ "g" ];
  [%expect
    {|
    060: FUNC g
    066: F_PUSH -1.5
    072: CALLHLL library(0), library_function(1), -1
    086: RETURN
    088: F_PUSH 0.
    094: RETURN
    096: ENDFUNC g
    Math.hll:1:1-19: Signature of Math.Abs does not match the base AIN
        1 | int Abs(string x);
            ^^^^^^^^^^^^^^^^^^
    |}]

let array_hll =
  ( "Array.hll",
    "void Alloc(ref array<hll_param> self, int Numof, int Numof2, int Numof3, \
     int Numof4);" )

let build_v12 src = build ~version:(12, 0) [ ("base.jaf", src); array_hll ]
let v12_project src = [ ("base.jaf", src); array_hll ]

(* The original compiler can make a readonly version of a function: a second
   function with the same name and types. *)
let add_readonly_version ain name =
  let f = Option.value_exn (Ain.get_function ain name) in
  Ain.write_function ain { f with index = (Ain.add_function ain name).index }

let print_versions ain name =
  Ain.function_iter ain ~f:(fun f ->
      if String.equal f.name name then
        printf "%d %s: address=%d vars=%d crc=%ld\n" f.index f.name f.address
          (List.length f.vars) f.crc)

let%expect_test "ain v12 readonly versions" =
  let src body =
    sprintf "class C { public: int n; int Get(); };\nint C::Get() { %s }" body
  in
  let run ~keep_crc =
    let ain = build_v12 (src "return this.n;") in
    add_readonly_version ain "C@Get";
    patch ain ~quiet:true ~keep_crc ~targets:[ "C::Get" ]
      (v12_project (src "int m = this.n; return m;"));
    print_versions ain "C@Get"
  in
  (* Both versions run the new code. *)
  run ~keep_crc:false;
  run ~keep_crc:true;
  [%expect
    {|
    1 C@Get: address=44 vars=1 crc=-1560739674
    2 C@Get: address=44 vars=1 crc=-1560739674
    1 C@Get: address=44 vars=1 crc=1212459943
    2 C@Get: address=44 vars=1 crc=1212459943
    |}]

let%expect_test "ain v12 readonly in the names of types" =
  let src =
    {|
class Box<T> { public: T Value; };
delegate void D<T>(T x);
void f(ref Box<int> b, D<int> d) {}
|}
  in
  let ain = build_v12 src in
  let s = Option.value_exn (Ain.get_struct ain "Box<int>") in
  Ain.write_struct ain { s with name = "Box<readonly int>" };
  let d = Option.value_exn (Ain.get_delegate ain "D<int>") in
  Ain.write_delegate ain { d with name = "D<readonly int>" };
  let nr_structs = Ain.nr_structs ain in
  let nr_delegates = Ain.nr_delegates ain in
  patch ain ~quiet:true ~targets:[ "f" ] (v12_project src);
  printf "added: %d structs, %d delegates\n"
    (Ain.nr_structs ain - nr_structs)
    (Ain.nr_delegates ain - nr_delegates);
  [%expect {| added: 0 structs, 0 delegates |}]

(* The base AIN of an interface whose method A has a readonly version, which
   takes the slot after A. *)
let interface_base () =
  let ain =
    build_v12
      {|
interface I { int A(); int A2(); int B(); };
class C implements I { public: int A(); int A2(); int B(); };
int C::A() { return 1; }
int C::A2() { return 1; }
int C::B() { return 2; }
int f(ref I i) { return 0; }
|}
  in
  List.iter [ "I"; "C" ] ~f:(fun c ->
      let f = Option.value_exn (Ain.get_function ain (c ^ "@A2")) in
      Ain.write_function ain { f with name = c ^ "@A" });
  ain

let interface_project ?(interface = "int A(); int B();") body =
  sprintf
    {|
interface I { %s };
class C implements I { public: int A(); int B(); int D(); };
int C::A() { return 1; }
int C::B() { return 2; }
int C::D() { return 3; }
int f(ref I i) { %s }
|}
    interface body

let%expect_test "ain v12 vtable slots of the base AIN" =
  (* B is in the slot 2, and the vtable of C has 3 slots. *)
  patch (interface_base ())
    (v12_project (interface_project "return i.B();"))
    ~targets:[ "f"; "C" ];
  [%expect
    {|
    220: FUNC f
    226: PUSHLOCALPAGE
    228: PUSH 0
    234: REFREF
    236: DUP_U2
    238: PUSH 0
    244: REF
    246: SWAP
    248: PUSH 2
    254: ADD
    256: REF
    258: CALLMETHOD 0
    264: RETURN
    266: PUSH 0
    272: RETURN
    274: ENDFUNC f
    280: FUNC C@0
    286: PUSHSTRUCTPAGE
    288: PUSH 0
    294: REF
    296: DUP
    298: PUSH 3
    304: PUSH -1
    310: PUSH -1
    316: PUSH -1
    322: CALLHLL library(0), library_function(0), 10
    336: DUP
    338: PUSH 0
    344: PUSH 4
    350: ASSIGN
    352: POP
    354: DUP
    356: PUSH 1
    362: PUSH 4
    368: ASSIGN
    370: POP
    372: DUP
    374: PUSH 2
    380: PUSH 6
    386: ASSIGN
    388: POP
    390: POP
    392: RETURN
    |}]

let%expect_test "ain v12 methods of existing interfaces" =
  let run interface =
    patch (interface_base ()) ~quiet:true ~targets:[ "f" ]
      (v12_project (interface_project ~interface "return 0;"))
  in
  run "int B(); int A();";
  run "int A(); int B(); int D();";
  [%expect
    {|
    base.jaf:2:1-35: Methods of interface I cannot be changed
        2 | interface I { int B(); int A(); };
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    base.jaf:2:1-44: Methods of interface I cannot be changed
        2 | interface I { int A(); int B(); int D(); };
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "ain v12 interfaces of existing classes" =
  let src implements =
    sprintf
      {|
interface I { int A(); };
interface J { int B(); };
class C implements %s { public: int A(); int B(); };
int C::A() { return 1; }
int C::B() { return 2; }
int f(ref J j) { return 0; }
|}
      implements
  in
  let run ?(targets = [ "f" ]) implements =
    patch
      (build_v12 (src "I"))
      ~quiet:true ~targets
      (v12_project (src implements))
  in
  run "J, I";
  run "I, J";
  run ~targets:[ "f"; "C" ] "I, J";
  [%expect
    {|
    base.jaf:4:1-55: Existing interfaces of C must keep their order
        4 | class C implements J, I { public: int A(); int B(); };
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    base.jaf:4:1-55: New interfaces of C require selecting C
        4 | class C implements I, J { public: int A(); int B(); };
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "ain v12 new interfaces and enums" =
  let run targets src =
    patch
      (build_v12 "int f() { return 1; }")
      ~targets ~quiet:true (v12_project src)
  in
  run [ "f" ] "interface I { int A(); }; int f() { return 1; }";
  run [ "f" ] "enum E { A }; int f() { return 1; }";
  run [ "f"; "I" ] "interface I { int A(); }; int f() { return 1; }";
  run [ "f"; "E" ] "enum E { A }; int f() { return E::A; }";
  [%expect
    {|
    base.jaf:1:1-26: New interface I must be selected
        1 | interface I { int A(); }; int f() { return 1; }
            ^^^^^^^^^^^^^^^^^^^^^^^^^
    base.jaf:1:1-14: New enum E must be selected
        1 | enum E { A }; int f() { return 1; }
            ^^^^^^^^^^^^^
    |}]

let%expect_test "ain v12 existing enums" =
  let ain = build_v12 "enum E { A }; int f() { return E::A; }" in
  print_function ain "E::GetList";
  (* An enum that is not selected keeps its functions. *)
  patch ain ~quiet:true ~targets:[ "f" ]
    (v12_project "enum E { A, B }; int f() { return E::B; }");
  print_function ain "E::GetList";
  patch ain ~quiet:true ~targets:[ "E" ]
    (v12_project "enum E { A, B }; int f() { return E::A; }");
  print_function ain "E::GetList";
  [%expect
    {|
    4 E::GetList: address=232 nr_args=0 vars=[array<enum<0>> result]
    4 E::GetList: address=232 nr_args=0 vars=[array<enum<0>> result]
    4 E::GetList: address=706 nr_args=0 vars=[array<enum<0>> result]
    |}]

let%expect_test "ain v12 member initializers of classes that are not selected" =
  let src =
    {|
delegate int D();
class C { public: D m_d = () => int { return 1; }; int n = 2; };
int f() { return 1; }
|}
  in
  let ain = build_v12 src in
  let nr_functions = Ain.nr_functions ain in
  patch ain ~quiet:true ~targets:[ "f" ] (v12_project src);
  printf "added: %d\n" (Ain.nr_functions ain - nr_functions);
  [%expect {| added: 0 |}]

let box_src body =
  sprintf
    {|
class Box<T> { public: T Value; void Set(T v); };
void Box<T>::Set(T v) { %s }
Box<int> g_int;
int f() { return 0; }
int g() { Box<string> b; b.Set("s"); return 0; }
|}
    body

let print_box_methods ain =
  List.iter
    [ "Box<int>@Set"; "Box<string>@Set"; "Box<float>@Set" ]
    ~f:(print_function ain)

let%expect_test "ain v12 class templates" =
  let patched = box_src "this.Value = v; this.Value = v;" in
  let run ?(targets = []) ?(extras = []) project =
    let ain = build_v12 (box_src "this.Value = v;") in
    patch ain ~quiet:true ~targets ~extras (v12_project project);
    print_box_methods ain
  in
  (* A target selects the method of all instances in the base AIN. *)
  run ~targets:[ "Box::Set" ] patched;
  (* So does a template in a patch file. *)
  run
    ~extras:[ ("fix.jaf", "void Box<T>::Set(T v) { this.Value = v; v = v; }") ]
    (box_src "this.Value = v;");
  (* An instance that the base AIN does not have is added. *)
  run ~targets:[ "f" ]
    (String.substr_replace_first patched ~pattern:"return 0;"
       ~with_:"Box<float> b; b.Set(1.0); return 0;");
  [%expect
    {|
    3 Box<int>@Set: address=212 nr_args=1 vars=[int v]
    4 Box<string>@Set: address=264 nr_args=1 vars=[string v]
    Box<float>@Set: none
    3 Box<int>@Set: address=212 nr_args=1 vars=[int v]
    4 Box<string>@Set: address=264 nr_args=1 vars=[string v]
    Box<float>@Set: none
    3 Box<int>@Set: address=130 nr_args=1 vars=[int v]
    4 Box<string>@Set: address=166 nr_args=1 vars=[string v]
    5 Box<float>@Set: address=302 nr_args=1 vars=[float v]
    |}]

let id_src body =
  sprintf
    {|
T Id<T>(T x) { %s }
int f() { return Id<int>(1); }
string g() { return Id<string>("s"); }
|}
    body

let%expect_test "ain v12 function templates" =
  let run targets body =
    let ain = build_v12 (id_src "return x;") in
    let nr_functions = Ain.nr_functions ain in
    patch ain ~quiet:true ~targets (v12_project (id_src body));
    printf "added: %d\n" (Ain.nr_functions ain - nr_functions);
    print_function ain "Id<int>";
    print_function ain "Id<string>"
  in
  (* A target selects all instances in the base AIN. *)
  run [ "Id" ] "T y = x; return y;";
  (* An instance in the base AIN is not compiled for its caller. *)
  run [ "f" ] "return x;";
  [%expect
    {|
    added: 0
    3 Id<int>: address=164 nr_args=1 vars=[int x, int y]
    4 Id<string>: address=218 nr_args=1 vars=[string x, string y]
    added: 0
    3 Id<int>: address=80 nr_args=1 vars=[int x]
    4 Id<string>: address=118 nr_args=1 vars=[string x]
    |}]

let%expect_test "ain v12 template errors" =
  let run ?(extras = []) src targets =
    patch (build_v12 src) ~targets ~extras ~quiet:true (v12_project src)
  in
  run (box_src "this.Value = v;") [ "Box<int>::Set" ];
  run (id_src "return x;") [ "Id<int>" ];
  run
    {|
class Unused<T> { public: void M(); };
void Unused<T>::M() {}
int f() { return 1; }
|}
    [ "Unused::M" ];
  run
    (box_src "this.Value = v;")
    ~extras:[ ("fix.jaf", "class Box { public: int Value; };") ]
    [];
  [%expect
    {|
    Unknown patch target: Box<int>::Set
    Unknown patch target: Id<int>
    Unused::M has no instances in the base AIN
    fix.jaf:1:1-34: Box is already declared
        1 | class Box { public: int Value; };
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    |}]
