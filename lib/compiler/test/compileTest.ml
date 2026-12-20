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
open Compiler

let sprintf = Printf.sprintf

let arg_to_string dasm ain (argtype : Bytecode.argtype) arg =
  match argtype with
  | Int -> Int32.to_string arg
  | Float -> Int32.float_of_bits arg |> Float.to_string
  | Address -> Int32.to_string arg
  | Function when Int32.(arg < 0l) -> Int32.to_string arg
  | Function -> (Ain.get_function_by_index ain (Int32.to_int_exn arg)).name
  | String ->
      sprintf "\"%s\""
        (Ain.get_string ain (Int32.to_int_exn arg) |> Option.value_exn)
  | Message ->
      sprintf "\'%s\'"
        (Ain.get_message ain (Int32.to_int_exn arg) |> Option.value_exn)
  | Local ->
      let f =
        Ain.get_function_by_index ain
          (Option.value_exn (Dasm.current_func dasm))
      in
      (List.nth_exn f.vars (Int32.to_int_exn arg)).name
  | Global -> sprintf "global(%ld)" arg
  | Struct -> sprintf "struct(%ld)" arg
  | Syscall ->
      Bytecode.string_of_syscall
        (Bytecode.syscall_of_int (Int32.to_int_exn arg))
  | Library -> sprintf "library(%ld)" arg
  | LibraryFunction -> sprintf "library_function(%ld)" arg
  | File -> (
      (* AIN v12 has no file name table. *)
      match Ain.get_file ain (Int32.to_int_exn arg) with
      | Some name -> name
      | None -> Int32.to_string arg)
  | Delegate -> sprintf "delegate(%ld)" arg
  | Switch -> sprintf "switch(%ld)" arg

let print_disassemble ain =
  let dasm = Dasm.create ain in
  while not (Dasm.eof dasm) do
    let opcode = Bytecode.opcode_of_int (Dasm.opcode dasm) in
    let argtypes = Dasm.argument_types dasm in
    let args = Dasm.arguments dasm in
    Stdio.printf "%03d: %s %s\n" (Dasm.addr dasm)
      (Bytecode.string_of_opcode opcode)
      (String.concat ~sep:", "
         (List.map2_exn ~f:(arg_to_string dasm ain) argtypes args));
    Dasm.next dasm
  done

(* Prints the code from "FUNC name" to "ENDFUNC name", the next FUNC, or
   EOF. *)
let print_function name ain =
  let dasm = Dasm.create ain in
  let printing = ref false in
  let is_named f =
    String.equal name (Ain.get_function_by_index ain (Int32.to_int_exn f)).name
  in
  while not (Dasm.eof dasm) do
    let opcode = Bytecode.opcode_of_int (Dasm.opcode dasm) in
    let argtypes = Dasm.argument_types dasm in
    let args = Dasm.arguments dasm in
    (match (opcode, args) with
    | FUNC, [ f ] -> printing := is_named f
    | EOF, _ -> printing := false
    | _ -> ());
    if !printing then
      Stdio.printf "%03d: %s %s\n" (Dasm.addr dasm)
        (Bytecode.string_of_opcode opcode)
        (String.concat ~sep:", "
           (List.map2_exn ~f:(arg_to_string dasm ain) argtypes args));
    (match (opcode, args) with
    | ENDFUNC, [ f ] when is_named f -> printing := false
    | _ -> ());
    Dasm.next dasm
  done

let compile_test ?(ain_version = (4, 0)) ?(hlls = [])
    ?(print = print_disassemble) input =
  let major, minor = ain_version in
  let ctx = Jaf.create_context (Ain.create major minor) in
  let debug_info = DebugInfo.create () in
  try
    let srcs =
      List.(
        append
          (map hlls ~f:(fun (name, _) ->
               Pje.Hll (name, Stdlib.Filename.chop_extension name)))
          [ Pje.Jaf "test.jaf" ])
    in
    Compile.compile ctx srcs debug_info (fun name ->
        List.Assoc.find hlls ~equal:String.equal name
        |> Option.value ~default:input);
    print ctx.ain
  with CompileError.Compile_error e ->
    CompileError.print_error e (fun _ -> Some input)

let%expect_test "empty function" =
  compile_test {|
    void f() {}
  |};
  [%expect
    {|
      000: FUNC f
      006: RETURN
      008: ENDFUNC f
      014: EOF test.jaf
      020: FUNC NULL
      026: EOF
    |}]

let%expect_test "return" =
  compile_test {|
    int f() {
      return 42;
    }
  |};
  [%expect
    {|
      000: FUNC f
      006: PUSH 42
      012: RETURN
      014: PUSH 0
      020: RETURN
      022: ENDFUNC f
      028: EOF test.jaf
      034: FUNC NULL
      040: EOF
    |}]

let%expect_test "lint inc" =
  compile_test {|
    void f() {
      lint i;
      i++;
    }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN i, 0
      016: PUSHLOCALPAGE
      018: PUSH 0
      024: DUP2
      026: REF
      028: DUP_X2
      030: POP
      032: LI_INC
      034: POP
      036: RETURN
      038: ENDFUNC f
      044: EOF test.jaf
      050: FUNC NULL
      056: EOF |}]

let%expect_test "compare lint and int" =
  compile_test {|
    void f(lint a) {
      a == 0;
      1 < a;
    }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALREF a
      012: PUSH 0
      018: EQUALE
      020: POP
      022: PUSH 1
      028: SH_LOCALREF a
      034: LT
      036: POP
      038: RETURN
      040: ENDFUNC f
      046: EOF test.jaf
      052: FUNC NULL
      058: EOF
    |}]

let%expect_test "local ref int" =
  compile_test {|
    void f() {
      ref int r;
    }
  |};
  [%expect
    {|
      000: FUNC f
      006: CALLSYS LockPeek
      012: POP
      014: PUSHLOCALPAGE
      016: PUSH 0
      022: DUP2
      024: REFREF
      026: POP
      028: DELETE
      030: PUSH -1
      036: PUSH 0
      042: R_ASSIGN
      044: POP
      046: POP
      048: CALLSYS UnlockPeek
      054: POP
      056: RETURN
      058: ENDFUNC f
      064: EOF test.jaf
      070: FUNC NULL
      076: EOF
    |}]

let%expect_test "local ref string" =
  compile_test {|
    void f() {
      ref string r;
    }
  |};
  [%expect
    {|
      000: FUNC f
      006: CALLSYS LockPeek
      012: POP
      014: PUSHLOCALPAGE
      016: PUSH 0
      022: DUP2
      024: REF
      026: DELETE
      028: PUSH -1
      034: ASSIGN
      036: POP
      038: CALLSYS UnlockPeek
      044: POP
      046: RETURN
      048: ENDFUNC f
      054: EOF test.jaf
      060: FUNC NULL
      066: EOF
  |}]

let%expect_test "jump statement" =
  compile_test
    {|
    #sfunc(void) {
      jumps "foo";
      jump sfunc;
    }
  |};
  [%expect
    {|
      000: FUNC sfunc
      006: S_PUSH "foo"
      012: CALLONJUMP
      014: SJUMP
      016: S_PUSH "sfunc"
      022: CALLONJUMP
      024: SJUMP
      026: ENDFUNC sfunc
      032: EOF test.jaf
      038: FUNC NULL
      044: EOF
  |}]

let%expect_test "new" =
  compile_test {|
      struct S {};
      ref S f(int i) { return new S; }
  |};
  [%expect
    {|
      000: FUNC f
      006: PUSHLOCALPAGE
      008: PUSH 1
      014: PUSH 0
      020: CALLSYS LockPeek
      026: POP
      028: NEW
      030: ASSIGN
      032: CALLSYS UnlockPeek
      038: POP
      040: DUP
      042: SP_INC
      044: RETURN
      046: PUSH -1
      052: RETURN
      054: ENDFUNC f
      060: EOF test.jaf
      066: FUNC NULL
      072: EOF
  |}]

let%expect_test "function returning ref" =
  compile_test {|
      struct S {};
      ref S f() { return f(); }
  |};
  [%expect
    {|
      000: FUNC f
      006: PUSHLOCALPAGE
      008: PUSH 0
      014: CALLFUNC f
      020: ASSIGN
      022: DUP
      024: SP_INC
      026: RETURN
      028: PUSH -1
      034: RETURN
      036: ENDFUNC f
      042: EOF test.jaf
      048: FUNC NULL
      054: EOF
  |}]

let%expect_test "ref_return_null" =
  compile_test
    {|
      struct S {};
      ref S f() {
        return NULL;
      }
      ref int g() {
        return NULL;
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSH -1
    012: RETURN
    014: PUSH -1
    020: RETURN
    022: ENDFUNC f
    028: FUNC g
    034: PUSH -1
    040: PUSH 0
    046: RETURN
    048: PUSH -1
    054: PUSH 0
    060: RETURN
    062: ENDFUNC g
    068: EOF test.jaf
    074: FUNC NULL
    080: EOF
    |}]

let%expect_test "return_struct_from_ref" =
  compile_test
    {|
      struct S {};
      ref S rs;
      ref S f() {
        return NULL;
      }
      S g() {
        return rs;
        return f();
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSH -1
    012: RETURN
    014: PUSH -1
    020: RETURN
    022: ENDFUNC f
    028: FUNC g
    034: PUSHGLOBALPAGE
    036: PUSH 0
    042: SR_REF struct(0)
    048: RETURN
    050: PUSHLOCALPAGE
    052: PUSH 0
    058: CALLFUNC f
    064: ASSIGN
    066: SR_REF2 struct(0)
    072: RETURN
    074: PUSH -1
    080: RETURN
    082: ENDFUNC g
    088: EOF test.jaf
    094: FUNC NULL
    100: EOF
    |}]

let%expect_test "local ref int" =
  compile_test
    {|
      struct S {
        void f(int a) {
          this.f(this.r);
        }
        ref int r;
      };
    |};
  [%expect
    {|
    000: FUNC S@f
    006: PUSHSTRUCTPAGE
    008: PUSHSTRUCTPAGE
    010: PUSH 0
    016: REFREF
    018: REF
    020: CALLMETHOD S@f
    026: RETURN
    028: EOF test.jaf
    034: FUNC NULL
    040: EOF
    |}]

let%expect_test "bool ? ref int : int" =
  compile_test
    {|
      int f(int a, ref int ra) {
        return a == 0 ? ra : a;
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALREF a
      012: PUSH 0
      018: EQUALE
      020: IFZ 44
      026: PUSHLOCALPAGE
      028: PUSH 1
      034: REFREF
      036: REF
      038: JUMP 50
      044: SH_LOCALREF a
      050: RETURN
      052: PUSH 0
      058: RETURN
      060: ENDFUNC f
      066: EOF test.jaf
      072: FUNC NULL
      078: EOF
    |}]

let%expect_test "bool ? ref : ref" =
  compile_test
    {|
      ref int f(bool b) {
        return b ? f(b) : NULL;
      }
  |};
  [%expect
    {|
    000: FUNC f
    006: SH_LOCALREF b
    012: IFZ 46
    018: PUSHLOCALPAGE
    020: PUSH 1
    026: SH_LOCALREF b
    032: CALLFUNC f
    038: R_ASSIGN
    040: JUMP 58
    046: PUSH -1
    052: PUSH 0
    058: DUP_U2
    060: SP_INC
    062: RETURN
    064: PUSH -1
    070: PUSH 0
    076: RETURN
    078: ENDFUNC f
    084: EOF test.jaf
    090: FUNC NULL
    096: EOF
    |}]

let%expect_test "assign this" =
  compile_test
    {|
      struct S {
        void f();
      };

      void S::f() {
        S s2;
        s2 = this;
      }
    |};
  [%expect
    {|
      000: FUNC S@f
      006: SH_LOCALDELETE s2
      012: SH_LOCALCREATE s2, struct(0)
      022: SH_LOCALREF s2
      028: PUSHSTRUCTPAGE
      030: SR_REF2 struct(0)
      036: PUSH 0
      042: SR_ASSIGN
      044: SR_POP
      046: RETURN
      048: EOF test.jaf
      054: FUNC NULL
      060: EOF
    |}]

let%expect_test "this as a value and as a reference" =
  compile_test
    {|
      struct S {
        S copy();
        bool same(ref S other);
      };

      S S::copy() {
        return this;
      }

      bool S::same(ref S other) {
        return this === other;
      }
    |};
  [%expect
    {|
    000: FUNC S@copy
    006: PUSHSTRUCTPAGE
    008: SR_REF2 struct(0)
    014: RETURN
    016: PUSH -1
    022: RETURN
    024: FUNC S@same
    030: PUSHSTRUCTPAGE
    032: SH_LOCALREF other
    038: EQUALE
    040: ITOB
    042: RETURN
    044: PUSH 0
    050: RETURN
    052: EOF test.jaf
    058: FUNC NULL
    064: EOF
    |}];
  compile_test ~ain_version:(11, 0)
    {|
      struct S {
        S copy();
        bool same(ref S other);
      };

      S S::copy() {
        return this;
      }

      bool S::same(ref S other) {
        return this === other;
      }
    |};
  [%expect
    {|
    000: FUNC S@copy
    006: PUSHSTRUCTPAGE
    008: A_REF
    010: RETURN
    012: PUSH -1
    018: RETURN
    020: FUNC S@same
    026: PUSHSTRUCTPAGE
    028: PUSHLOCALPAGE
    030: PUSH 0
    036: REF
    038: EQUALE
    040: ITOB
    042: RETURN
    044: PUSH 0
    050: RETURN
    052: EOF test.jaf
    058: FUNC NULL
    064: EOF
    |}]

let%expect_test "deref struct assign" =
  compile_test
    {|
      struct S {};
      ref S ref_s(ref S rs) {
        S s;
        s = ref_s(rs);
        return rs;
      }
    |};
  [%expect
    {|
    000: FUNC ref_s
    006: SH_LOCALDELETE s
    012: SH_LOCALCREATE s, struct(0)
    022: SH_LOCALREF s
    028: PUSHLOCALPAGE
    030: PUSH 2
    036: SH_LOCALREF rs
    042: CALLFUNC ref_s
    048: ASSIGN
    050: SR_REF2 struct(0)
    056: PUSH 0
    062: SR_ASSIGN
    064: POP
    066: SH_LOCALREF rs
    072: DUP
    074: SP_INC
    076: RETURN
    078: PUSH -1
    084: RETURN
    086: ENDFUNC ref_s
    092: EOF test.jaf
    098: FUNC NULL
    104: EOF
    |}]

let%expect_test "ref struct assign" =
  compile_test
    {|
      struct S {};
      ref S f() {
        ref S r = f();
        return r;
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: CALLSYS LockPeek
      012: POP
      014: PUSHLOCALPAGE
      016: PUSH 0
      022: DUP2
      024: REF
      026: DELETE
      028: DUP2
      030: PUSHLOCALPAGE
      032: PUSH 1
      038: CALLFUNC f
      044: ASSIGN
      046: ASSIGN
      048: DUP_X2
      050: POP
      052: REF
      054: SP_INC
      056: POP
      058: CALLSYS UnlockPeek
      064: POP
      066: SH_LOCALREF r
      072: DUP
      074: SP_INC
      076: RETURN
      078: PUSH -1
      084: RETURN
      086: ENDFUNC f
      092: EOF test.jaf
      098: FUNC NULL
      104: EOF
  |}]

let%expect_test "local ref int assign" =
  compile_test
    {|
      ref int f() {
        ref int r = f();
        return r;
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: CALLSYS LockPeek
      012: POP
      014: PUSHLOCALPAGE
      016: PUSH 0
      022: DUP2
      024: REFREF
      026: POP
      028: DELETE
      030: DUP2
      032: PUSHLOCALPAGE
      034: PUSH 2
      040: CALLFUNC f
      046: R_ASSIGN
      048: R_ASSIGN
      050: POP
      052: POP
      054: REF
      056: SP_INC
      058: CALLSYS UnlockPeek
      064: POP
      066: PUSHLOCALPAGE
      068: PUSH 0
      074: REFREF
      076: DUP_U2
      078: SP_INC
      080: RETURN
      082: PUSH -1
      088: PUSH 0
      094: RETURN
      096: ENDFUNC f
      102: EOF test.jaf
      108: FUNC NULL
      114: EOF
  |}]

(* The `<-` reassignment operator derives the SP_INC page from the source
   lvalue. This matches the SDK compiler. *)
let%expect_test "local ref int reassign" =
  compile_test
    {|
      int f(ref int a, ref int b) {
        a <- b;
        return a;
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: CALLSYS LockPeek
      012: POP
      014: PUSHLOCALPAGE
      016: PUSH 0
      022: DUP2
      024: REFREF
      026: POP
      028: DELETE
      030: PUSHLOCALPAGE
      032: PUSH 2
      038: REFREF
      040: DUP_U2
      042: SP_INC
      044: R_ASSIGN
      046: POP
      048: POP
      050: CALLSYS UnlockPeek
      056: POP
      058: PUSHLOCALPAGE
      060: PUSH 0
      066: REFREF
      068: REF
      070: RETURN
      072: PUSH 0
      078: RETURN
      080: ENDFUNC f
      086: EOF test.jaf
      092: FUNC NULL
      098: EOF
    |}]

let%expect_test "ref struct reassign" =
  compile_test
    {|
      struct S {};
      void f(ref S a, ref S b) {
        a <- b;
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: CALLSYS LockPeek
    012: POP
    014: PUSHLOCALPAGE
    016: PUSH 0
    022: DUP2
    024: REF
    026: DELETE
    028: SH_LOCALREF b
    034: DUP
    036: SP_INC
    038: ASSIGN
    040: POP
    042: CALLSYS UnlockPeek
    048: POP
    050: RETURN
    052: ENDFUNC f
    058: EOF test.jaf
    064: FUNC NULL
    070: EOF
    |}]

let%expect_test "struct ref int assign" =
  compile_test
    {|
    struct S { ref int r; };
    S g_s;
    void f() {
      g_s.r = 42;
    }
  |};
  [%expect
    {|
    000: FUNC f
    006: SH_GLOBALREF global(0)
    012: PUSH 0
    018: REFREF
    020: PUSH 42
    026: ASSIGN
    028: POP
    030: RETURN
    032: ENDFUNC f
    038: EOF test.jaf
    044: FUNC NULL
    050: EOF
    |}]

let%expect_test "syscall" =
  compile_test {|
      void f() { system.Exit(42); }
  |};
  [%expect
    {|
      000: FUNC f
      006: PUSH 42
      012: CALLSYS Exit
      018: RETURN
      020: ENDFUNC f
      026: EOF test.jaf
      032: FUNC NULL
      038: EOF
  |}]

let%expect_test "global array initializer" =
  compile_test {|
      array@int a[10];
      void f() {}
  |};
  [%expect
    {|
      000: FUNC f
      006: RETURN
      008: ENDFUNC f
      014: EOF test.jaf
      020: FUNC 0
      026: PUSHGLOBALPAGE
      028: PUSH 0
      034: PUSH 10
      040: PUSH 1
      046: A_ALLOC
      048: RETURN
      050: ENDFUNC 0
      056: FUNC NULL
      062: EOF
    |}]

let%expect_test "if" =
  compile_test
    {|
      void f() {
        int i = 1;
        if (i) {
          i = 2;
        }
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN i, 1
      016: SH_LOCALREF i
      022: IFZ 44
      028: SH_LOCALASSIGN i, 2
      038: JUMP 44
      044: RETURN
      046: ENDFUNC f
      052: EOF test.jaf
      058: FUNC NULL
      064: EOF
    |}]

let%expect_test "if-else" =
  compile_test
    {|
      void f() {
        int i = 1;
        if (i) {
          i = 2;
        } else {
          i = 3;
        }
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN i, 1
      016: SH_LOCALREF i
      022: IFZ 44
      028: SH_LOCALASSIGN i, 2
      038: JUMP 54
      044: SH_LOCALASSIGN i, 3
      054: RETURN
      056: ENDFUNC f
      062: EOF test.jaf
      068: FUNC NULL
      074: EOF
    |}]

let%expect_test "for-loop" =
  compile_test
    {|
      void f() {
        int i;
        for (i = 0; i < 10; i++) {
          continue;
          break;
        }
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN i, 0
      016: SH_LOCALASSIGN i, 0
      026: SH_LOCALREF i
      032: PUSH 10
      038: LT
      040: IFZ 82
      046: JUMP 64
      052: SH_LOCALINC i
      058: JUMP 26
      064: JUMP 52
      070: JUMP 82
      076: JUMP 52
      082: RETURN
      084: ENDFUNC f
      090: EOF test.jaf
      096: FUNC NULL
      102: EOF
    |}]

let%expect_test "for-inconly" =
  compile_test
    {|
      void f() {
        int i;
        for (;; i++) {
          continue;
          break;
        }
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN i, 0
      016: JUMP 34
      022: SH_LOCALINC i
      028: JUMP 16
      034: JUMP 22
      040: JUMP 52
      046: JUMP 22
      052: RETURN
      054: ENDFUNC f
      060: EOF test.jaf
      066: FUNC NULL
      072: EOF
    |}]

let%expect_test "forever" =
  compile_test
    {|
      void f() {
        for (;;) {
          continue;
          break;
        }
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: JUMP 6
      012: JUMP 24
      018: JUMP 6
      024: RETURN
      026: ENDFUNC f
      032: EOF test.jaf
      038: FUNC NULL
      044: EOF
    |}]

let%expect_test "logical-not" =
  compile_test {|
      void f() {
        bool b;
        b = !b;
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALASSIGN b, 0
      016: PUSHLOCALPAGE
      018: PUSH 0
      024: SH_LOCALREF b
      030: NOT
      032: ITOB
      034: ASSIGN
      036: POP
      038: RETURN
      040: ENDFUNC f
      046: EOF test.jaf
      052: FUNC NULL
      058: EOF
    |}]

let%expect_test "self reference in initval" =
  compile_test {|
      void f() {
        string s = s = "a";
      }
  |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALREF s
      012: SH_LOCALREF s
      018: S_PUSH "a"
      024: S_ASSIGN
      026: S_ASSIGN
      028: S_POP
      030: RETURN
      032: ENDFUNC f
      038: EOF test.jaf
      044: FUNC NULL
      050: EOF
    |}]

let%expect_test "functype with string initval" =
  compile_test
    {|
        functype void funcptr(void);
        void f() {
          funcptr fp = "f";
        }
    |};
  [%expect
    {|
      000: FUNC f
      006: PUSHLOCALPAGE
      008: PUSH 0
      014: S_PUSH "f"
      020: PUSH 0
      026: FT_ASSIGNS
      028: S_POP
      030: RETURN
      032: ENDFUNC f
      038: EOF test.jaf
      044: FUNC NULL
      050: EOF |}]

let%expect_test "local delete" =
  compile_test
    {|
        struct S {};
        void f() {
          for (;;) {
            ref int r;
            array@int a;
            S s;
          }
        }
    |};
  [%expect
    {|
        000: FUNC f
        006: CALLSYS LockPeek
        012: POP
        014: PUSHLOCALPAGE
        016: PUSH 0
        022: DUP2
        024: REFREF
        026: POP
        028: DELETE
        030: PUSH -1
        036: PUSH 0
        042: R_ASSIGN
        044: POP
        046: POP
        048: CALLSYS UnlockPeek
        054: POP
        056: PUSHLOCALPAGE
        058: PUSH 2
        064: A_FREE
        066: SH_LOCALDELETE s
        072: SH_LOCALCREATE s, struct(0)
        082: SH_LOCALDELETE s
        088: PUSHLOCALPAGE
        090: PUSH 2
        096: A_FREE
        098: SH_LOCALDELETE r
        104: JUMP 6
        110: RETURN
        112: ENDFUNC f
        118: EOF test.jaf
        124: FUNC NULL
        130: EOF |}]

let%expect_test "for-init variable in the enclosing block" =
  compile_test
    {|
      struct S { int n; };
      void f(bool x) {
        {
          for (S s; x;) {
            if (x) break;
            continue;
          }
          s.n = 1;
        }
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: SH_LOCALDELETE s
    012: SH_LOCALCREATE s, struct(0)
    022: SH_LOCALREF x
    028: IFZ 82
    034: JUMP 46
    040: JUMP 22
    046: SH_LOCALREF x
    052: IFZ 70
    058: JUMP 82
    064: JUMP 70
    070: JUMP 40
    076: JUMP 40
    082: SH_LOCALREF s
    088: PUSH 0
    094: PUSH 1
    100: ASSIGN
    102: POP
    104: SH_LOCALDELETE s
    110: RETURN
    112: ENDFUNC f
    118: EOF test.jaf
    124: FUNC NULL
    130: EOF
    |}];
  compile_test ~ain_version:(12, 0)
    {|
      class C { public: int n; };
      void f(bool x) {
        {
          for (C c; x;) {
            if (x) break;
            continue;
          }
          c.n = 1;
        }
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 1
    014: DUP2
    016: REF
    018: DELETE
    020: DUP2
    022: NEW struct(0), -1
    032: ASSIGN
    034: POP
    036: POP
    038: POP
    040: PUSHLOCALPAGE
    042: PUSH 0
    048: REF
    050: IFZ 114
    056: JUMP 74
    062: JUMP 40
    068: JUMP 40
    074: PUSHLOCALPAGE
    076: PUSH 0
    082: REF
    084: IFNZ 96
    090: JUMP 102
    096: JUMP 114
    102: JUMP 62
    108: JUMP 62
    114: PUSHLOCALPAGE
    116: PUSH 1
    122: REF
    124: PUSH 0
    130: PUSH 1
    136: ASSIGN
    138: POP
    140: PUSHLOCALPAGE
    142: PUSH 1
    148: DUP2
    150: REF
    152: DELETE
    154: PUSH -1
    160: ASSIGN
    162: POP
    164: RETURN
    166: ENDFUNC f
    172: EOF 0
    178: FUNC NULL
    |}]

let%expect_test "local delete with goto" =
  compile_test
    {|
      struct S {};
      void f() {
        S s1;
        for (;;) {
          S s2;
          goto skip;
        }
        skip:
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: SH_LOCALDELETE s1
      012: SH_LOCALCREATE s1, struct(0)
      022: SH_LOCALDELETE s2
      028: SH_LOCALCREATE s2, struct(0)
      038: SH_LOCALDELETE s2
      044: JUMP 62
      050: SH_LOCALDELETE s2
      056: JUMP 22
      062: RETURN
      064: ENDFUNC f
      070: EOF test.jaf
      076: FUNC NULL
      082: EOF
    |}]

let%expect_test "member pointer" =
  compile_test
    {|
      struct S {
        int a;
        int b;
      };
      void f(array@S as) {
        as.SortBy(&S::b);
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: PUSHLOCALPAGE
      008: PUSH 0
      014: PUSH 1
      020: A_SORT_MEM
      022: RETURN
      024: ENDFUNC f
      030: EOF test.jaf
      036: FUNC NULL
      042: EOF
    |}]

let%expect_test "dg_return_null" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      dg f() {
        return NULL;
      }
      unknown_delegate g() {
        return NULL;
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: DG_NEW
    008: RETURN
    010: PUSH -1
    016: RETURN
    018: ENDFUNC f
    024: FUNC g
    030: DG_NEW
    032: RETURN
    034: PUSH -1
    040: RETURN
    042: ENDFUNC g
    048: EOF test.jaf
    054: FUNC NULL
    060: EOF
    |}]

let%expect_test "dg_set" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f() {
        dg d = &f;
      }
    |};
  [%expect
    {|
      000: FUNC f
      006: PUSHLOCALPAGE
      008: PUSH 0
      014: REF
      016: PUSH 1
      022: PUSH -1
      028: SWAP
      030: DG_SET
      032: RETURN
      034: ENDFUNC f
      040: EOF test.jaf
      046: FUNC NULL
      052: EOF
    |}]

let%expect_test "dg_copy" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f(dg d) {
        dg dd = d;
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 1
    014: REF
    016: PUSHLOCALPAGE
    018: PUSH 0
    024: REF
    026: DG_COPY
    028: DG_ASSIGN
    030: DG_POP
    032: RETURN
    034: ENDFUNC f
    040: EOF test.jaf
    046: FUNC NULL
    052: EOF
    |}]

let%expect_test "dg_set_string" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f() {
        dg d = "f";
        d = "f";
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: REF
    016: S_PUSH "f"
    022: PUSH -1
    028: SWAP
    030: PUSH 0
    036: DG_STR_TO_METHOD
    038: DG_SET
    040: PUSHLOCALPAGE
    042: PUSH 0
    048: REF
    050: S_PUSH "f"
    056: PUSH -1
    062: SWAP
    064: PUSH 0
    070: DG_STR_TO_METHOD
    072: DG_SET
    074: RETURN
    076: ENDFUNC f
    082: EOF test.jaf
    088: FUNC NULL
    094: EOF
    |}]

let%expect_test "ref delegate string assign" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f(ref dg d) {
        d = "f";
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: SH_LOCALREF d
    012: S_PUSH "f"
    018: PUSH -1
    024: SWAP
    026: PUSH 0
    032: DG_STR_TO_METHOD
    034: DG_SET
    036: RETURN
    038: ENDFUNC f
    044: EOF test.jaf
    050: FUNC NULL
    056: EOF
    |}]

let%expect_test "dg_add_string" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f() {
        dg d;
        d += "f";
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: REF
    016: DG_CLEAR
    018: PUSHLOCALPAGE
    020: PUSH 0
    026: REF
    028: S_PUSH "f"
    034: PUSH -1
    040: SWAP
    042: PUSH 0
    048: DG_STR_TO_METHOD
    050: DG_ADD
    052: RETURN
    054: ENDFUNC f
    060: EOF test.jaf
    066: FUNC NULL
    072: EOF
    |}]

let%expect_test "dg_from_string" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f(dg d) {}
      void g() {
        f("g");
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: RETURN
    008: ENDFUNC f
    014: FUNC g
    020: S_PUSH "g"
    026: PUSH -1
    032: SWAP
    034: PUSH 0
    040: DG_STR_TO_METHOD
    042: DG_NEW_FROM_METHOD
    044: CALLFUNC f
    050: RETURN
    052: ENDFUNC g
    058: EOF test.jaf
    064: FUNC NULL
    070: EOF
    |}]

let%expect_test "dg_erase" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      void f() {
        dg d;
        d.Erase(&f);
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: REF
    016: DG_CLEAR
    018: PUSHLOCALPAGE
    020: PUSH 0
    026: REF
    028: PUSH 1
    034: PUSH -1
    040: SWAP
    042: DG_ERASE
    044: RETURN
    046: ENDFUNC f
    052: EOF test.jaf
    058: FUNC NULL
    064: EOF
    |}]

let%expect_test "dg_argument" =
  compile_test ~ain_version:(6, 10)
    {|
      delegate void dg();
      class C {
        void f() {
          g(this.f);
        }
        void g(dg d) {
          g(d);
        }
      };
    |};
  [%expect
    {|
    000: FUNC C@f
    006: PUSHSTRUCTPAGE
    008: PUSHSTRUCTPAGE
    010: PUSH 1
    016: DG_NEW_FROM_METHOD
    018: CALLMETHOD C@g
    024: RETURN
    026: FUNC C@g
    032: PUSHSTRUCTPAGE
    034: PUSHLOCALPAGE
    036: PUSH 0
    042: REF
    044: DG_COPY
    046: CALLMETHOD C@g
    052: RETURN
    054: EOF test.jaf
    060: FUNC NULL
    066: EOF
    |}]

let%expect_test "HLL-implemented builtin methods" =
  compile_test ~ain_version:(8, 0)
    ~hlls:
      [
        ("String.hll", "void foo(ref string self);");
        ("Int.hll", "void bar(ref int self);");
      ]
    {|
      void f(string s, int i) {
        s.foo();
        "a".foo();
        i.bar();
      }
    |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: REF
    016: CALLHLL library(0), library_function(0)
    026: S_PUSH "a"
    032: CALLHLL library(0), library_function(0)
    042: PUSHLOCALPAGE
    044: PUSH 1
    050: CALLHLL library(1), library_function(0)
    060: RETURN
    062: ENDFUNC f
    068: EOF test.jaf
    074: FUNC NULL
    080: EOF
    |}]

let print_default_args ain =
  Ain.function_iter ain ~f:(fun f ->
      List.iter (Ain.Function.logical_parameters f) ~f:(fun v ->
          match v.initval with
          | None -> ()
          | Some initval ->
              Stdio.printf "%s %s = %s\n" f.name v.name
                (match initval with
                | Void -> "(void)"
                | Int i -> Int32.to_string i
                | Float x -> Float.to_string x
                | String s -> sprintf "\"%s\"" s)))

let%expect_test "default arguments" =
  compile_test ~ain_version:(8, 0) ~print:print_default_args
    {|
      const bool true = 1;
      delegate void dg();
      class C {
        void f(int a = -1, bool b = true);
      };
      void C::f(int a, bool b) {}
      void g(float x = 1.5, string s = "abc", int n, dg d = NULL) {}
    |};
  [%expect
    {|
    C@f a = -1
    C@f b = 1
    g x = 1.5
    g s = "abc"
    g d = (void)
    |}]

let%expect_test "comma operator in reference context" =
  compile_test
    {|
      void g(ref int x) {}
      void f() {
        int i;
        ref int ri;
        g((i, ri));     // left operand evaluated and discarded, ri passed by reference
        ri <- (i, ri);  // same, in a reference assignment
      }
    |};
  [%expect
    {|
    000: FUNC g
    006: RETURN
    008: ENDFUNC g
    014: FUNC f
    020: SH_LOCALASSIGN i, 0
    030: CALLSYS LockPeek
    036: POP
    038: PUSHLOCALPAGE
    040: PUSH 1
    046: DUP2
    048: REFREF
    050: POP
    052: DELETE
    054: PUSH -1
    060: PUSH 0
    066: R_ASSIGN
    068: POP
    070: POP
    072: CALLSYS UnlockPeek
    078: POP
    080: SH_LOCALREF i
    086: POP
    088: PUSHLOCALPAGE
    090: PUSH 1
    096: REFREF
    098: CALLFUNC g
    104: CALLSYS LockPeek
    110: POP
    112: PUSHLOCALPAGE
    114: PUSH 1
    120: DUP2
    122: REFREF
    124: POP
    126: DELETE
    128: SH_LOCALREF i
    134: POP
    136: PUSHLOCALPAGE
    138: PUSH 1
    144: REFREF
    146: DUP_U2
    148: SP_INC
    150: R_ASSIGN
    152: POP
    154: POP
    156: CALLSYS UnlockPeek
    162: POP
    164: RETURN
    166: ENDFUNC f
    172: EOF test.jaf
    178: FUNC NULL
    184: EOF
    |}]

let%expect_test "global group before v5" =
  compile_test {|
globalgroup G { int a; }
  |};
  [%expect
    {|
    test.jaf:2:1-25: Global groups require AIN version 5 or later
        2 | globalgroup G { int a; }
            ^^^^^^^^^^^^^^^^^^^^^^^^
    |}]

let%expect_test "v12 copies of borrowed objects" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    void g(string s, ref string r) {}
    string f(string a) {
      g(a, a);
      return a;
    }
  |};
  [%expect
    {|
    014: FUNC f
    020: PUSHLOCALPAGE
    022: PUSH 0
    028: REF
    030: A_REF
    032: PUSHLOCALPAGE
    034: PUSH 0
    040: REF
    042: CALLFUNC g
    048: PUSHLOCALPAGE
    050: PUSH 0
    056: REF
    058: A_REF
    060: RETURN
    062: S_PUSH ""
    068: RETURN
    070: ENDFUNC f
    |}]

let%expect_test "v12 temporary of a call that returns a reference" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    class C { public: int n; };
    C g_c;
    ref C Get() { return g_c; }
    void f() {
      Get().n = 1;
      if (Get().n == 2) {}
      Get();
    }
  |};
  [%expect
    {|
    036: FUNC f
    042: CALLFUNC Get
    048: PUSHLOCALPAGE
    050: PUSH 0
    056: REF
    058: DELETE
    060: PUSHLOCALPAGE
    062: SWAP
    064: PUSH 0
    070: SWAP
    072: ASSIGN
    074: PUSH 0
    080: PUSH 1
    086: ASSIGN
    088: PUSHLOCALPAGE
    090: PUSH 0
    096: DUP2
    098: REF
    100: DELETE
    102: PUSH -1
    108: ASSIGN
    110: POP
    112: POP
    114: CALLFUNC Get
    120: PUSHLOCALPAGE
    122: PUSH 1
    128: REF
    130: DELETE
    132: PUSHLOCALPAGE
    134: SWAP
    136: PUSH 1
    142: SWAP
    144: ASSIGN
    146: PUSH 0
    152: REF
    154: PUSH 2
    160: EQUALE
    162: PUSHLOCALPAGE
    164: PUSH 1
    170: DUP2
    172: REF
    174: DELETE
    176: PUSH -1
    182: ASSIGN
    184: POP
    186: IFNZ 198
    192: JUMP 198
    198: CALLFUNC Get
    204: PUSHLOCALPAGE
    206: PUSH 2
    212: REF
    214: DELETE
    216: PUSHLOCALPAGE
    218: SWAP
    220: PUSH 2
    226: SWAP
    228: ASSIGN
    230: PUSHLOCALPAGE
    232: PUSH 2
    238: DUP2
    240: REF
    242: DELETE
    244: PUSH -1
    250: ASSIGN
    252: POP
    254: POP
    256: RETURN
    258: ENDFUNC f
    |}]

let%expect_test "v11 temporary of a call that returns a reference" =
  compile_test ~ain_version:(11, 0) ~print:(print_function "f")
    {|
    class C { public: int n; };
    C g_c;
    ref C Get() { return g_c; }
    void f() { Get().n = 1; }
  |};
  [%expect
    {|
    036: FUNC f
    042: CALLFUNC Get
    048: PUSHLOCALPAGE
    050: PUSH 0
    056: REF
    058: CHECKUDO
    060: PUSHLOCALPAGE
    062: SWAP
    064: PUSH 0
    070: SWAP
    072: ASSIGN
    074: PUSH 0
    080: PUSH 1
    086: ASSIGN
    088: SH_LOCALDELETE <dummy : Getの戻り値>
    094: POP
    096: RETURN
    098: ENDFUNC f
    |}]

let%expect_test "v12 temporary of new" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    class C { public: int n; };
    void g(ref C c) {}
    void f() { g(new C); }
  |};
  [%expect
    {|
    014: FUNC f
    020: PUSHLOCALPAGE
    022: PUSH 0
    028: REF
    030: DELETE
    032: PUSHLOCALPAGE
    034: PUSH 0
    040: NEW struct(0), -1
    050: ASSIGN
    052: CALLFUNC g
    058: PUSHLOCALPAGE
    060: PUSH 0
    066: DUP2
    068: REF
    070: DELETE
    072: PUSH -1
    078: ASSIGN
    080: POP
    082: RETURN
    084: ENDFUNC f
    |}]

let%expect_test "v12 temporary object at the left of a dot" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    class C { public: int n; };
    C Make() { C c; return c; }
    int f() { return Make().n; }
  |};
  [%expect
    {|
    068: FUNC f
    074: CALLFUNC Make
    080: PUSHLOCALPAGE
    082: PUSH 0
    088: REF
    090: DELETE
    092: PUSHLOCALPAGE
    094: SWAP
    096: PUSH 0
    102: SWAP
    104: ASSIGN
    106: PUSH 0
    112: REF
    114: RETURN
    116: PUSH 0
    122: RETURN
    124: ENDFUNC f
    |}]

let%expect_test "v12 temporary objects of reference arguments" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    void g(ref string s) {}
    void f(bool b, string a) {
      g("x");
      g(b ? a : a + "y");
    }
  |};
  [%expect
    {|
    014: FUNC f
    020: S_PUSH "x"
    026: PUSHLOCALPAGE
    028: PUSH 2
    034: REF
    036: DELETE
    038: PUSHLOCALPAGE
    040: SWAP
    042: PUSH 2
    048: SWAP
    050: ASSIGN
    052: CALLFUNC g
    058: PUSHLOCALPAGE
    060: PUSH 2
    066: DUP2
    068: REF
    070: DELETE
    072: PUSH -1
    078: ASSIGN
    080: POP
    082: PUSHLOCALPAGE
    084: PUSH 0
    090: REF
    092: IFZ 114
    098: PUSHLOCALPAGE
    100: PUSH 1
    106: REF
    108: JUMP 160
    114: PUSHLOCALPAGE
    116: PUSH 1
    122: REF
    124: A_REF
    126: S_PUSH "y"
    132: S_ADD
    134: PUSHLOCALPAGE
    136: PUSH 3
    142: REF
    144: DELETE
    146: PUSHLOCALPAGE
    148: SWAP
    150: PUSH 3
    156: SWAP
    158: ASSIGN
    160: CALLFUNC g
    166: PUSHLOCALPAGE
    168: PUSH 3
    174: DUP2
    176: REF
    178: DELETE
    180: PUSH -1
    186: ASSIGN
    188: POP
    190: RETURN
    192: ENDFUNC f
    |}]

let%expect_test "v12 temporary of a value for a reference to a scalar" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    void g(ref int r) {}
    void f(int a) {
      g(a + 1);
      g(a);
    }
  |};
  [%expect
    {|
    014: FUNC f
    020: PUSHLOCALPAGE
    022: PUSH 0
    028: REF
    030: PUSH 1
    036: ADD
    038: PUSHLOCALPAGE
    040: SWAP
    042: PUSH 1
    048: SWAP
    050: ASSIGN
    052: POP
    054: PUSHLOCALPAGE
    056: PUSH 1
    062: CALLFUNC g
    068: PUSHLOCALPAGE
    070: PUSH 0
    076: CALLFUNC g
    082: RETURN
    084: ENDFUNC f
    |}]

let%expect_test "v12 temporary objects of reference assignments" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    string Make() { return ""; }
    ref string f() {
      ref string r = Make();
      r <- Make();
      return Make();
    }
  |};
  [%expect
    {|
    028: FUNC f
    034: PUSHLOCALPAGE
    036: PUSH 0
    042: DUP2
    044: REF
    046: DELETE
    048: CALLFUNC Make
    054: PUSHLOCALPAGE
    056: PUSH 1
    062: REF
    064: DELETE
    066: PUSHLOCALPAGE
    068: SWAP
    070: PUSH 1
    076: SWAP
    078: ASSIGN
    080: ASSIGN
    082: SP_INC
    084: PUSHLOCALPAGE
    086: PUSH 1
    092: DUP2
    094: REF
    096: DELETE
    098: PUSH -1
    104: ASSIGN
    106: POP
    108: PUSHLOCALPAGE
    110: PUSH 0
    116: DUP2
    118: REF
    120: CALLFUNC Make
    126: PUSHLOCALPAGE
    128: PUSH 2
    134: REF
    136: DELETE
    138: PUSHLOCALPAGE
    140: SWAP
    142: PUSH 2
    148: SWAP
    150: ASSIGN
    152: SWAP
    154: DELETE
    156: ASSIGN
    158: SP_INC
    160: PUSHLOCALPAGE
    162: PUSH 2
    168: DUP2
    170: REF
    172: DELETE
    174: PUSH -1
    180: ASSIGN
    182: POP
    184: CALLFUNC Make
    190: PUSHLOCALPAGE
    192: PUSH 3
    198: REF
    200: DELETE
    202: PUSHLOCALPAGE
    204: SWAP
    206: PUSH 3
    212: SWAP
    214: ASSIGN
    216: DUP
    218: SP_INC
    220: RETURN
    222: PUSH -1
    228: RETURN
    230: ENDFUNC f
    |}]

let%expect_test "v12 copy of the initializer of a struct variable" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    {|
    class C { public: int n; };
    void f(C c) { C d = c; }
  |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 1
    014: DUP2
    016: REF
    018: DELETE
    020: DUP2
    022: NEW struct(0), -1
    032: ASSIGN
    034: POP
    036: REF
    038: PUSHLOCALPAGE
    040: PUSH 0
    046: REF
    048: A_REF
    050: SR_ASSIGN
    052: DELETE
    054: RETURN
    056: ENDFUNC f
    |}]

let%expect_test "v12 release of local variables" =
  compile_test ~ain_version:(12, 0)
    ~hlls:[ ("Array.hll", "void Free(ref array<hll_param> self);") ]
    ~print:(print_function "f")
    {|
    class C { public: int n; };
    void f(ref C p) {
      for (int i = 0; i < 2; i++) {
        C s;
        ref C r = p;
        array<int> a;
        if (i == 0) continue;
        if (i == 1) break;
      }
      C t;
    }
  |};
  [%expect
    {|
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 1
    014: PUSH 0
    020: ASSIGN
    022: POP
    024: PUSHLOCALPAGE
    026: PUSH 1
    032: REF
    034: PUSH 2
    040: LT
    042: IFZ 466
    048: JUMP 86
    054: PUSHLOCALPAGE
    056: PUSH 1
    062: DUP2
    064: REF
    066: DUP_X2
    068: POP
    070: INC
    072: POP
    074: JUMP 24
    080: JUMP 24
    086: PUSHLOCALPAGE
    088: PUSH 2
    094: DUP2
    096: REF
    098: DELETE
    100: DUP2
    102: NEW struct(0), -1
    112: ASSIGN
    114: POP
    116: POP
    118: POP
    120: PUSHLOCALPAGE
    122: PUSH 3
    128: DUP2
    130: REF
    132: DELETE
    134: PUSHLOCALPAGE
    136: PUSH 0
    142: REF
    144: ASSIGN
    146: SP_INC
    148: PUSHLOCALPAGE
    150: PUSH 4
    156: REF
    158: CALLHLL library(0), library_function(0), 10
    172: PUSHLOCALPAGE
    174: PUSH 1
    180: REF
    182: PUSH 0
    188: EQUALE
    190: IFNZ 202
    196: JUMP 280
    202: PUSHLOCALPAGE
    204: PUSH 4
    210: REF
    212: CALLHLL library(0), library_function(0), 10
    226: PUSHLOCALPAGE
    228: PUSH 3
    234: DUP2
    236: REF
    238: DELETE
    240: PUSH -1
    246: ASSIGN
    248: POP
    250: PUSHLOCALPAGE
    252: PUSH 2
    258: DUP2
    260: REF
    262: DELETE
    264: PUSH -1
    270: ASSIGN
    272: POP
    274: JUMP 54
    280: PUSHLOCALPAGE
    282: PUSH 1
    288: REF
    290: PUSH 1
    296: EQUALE
    298: IFNZ 310
    304: JUMP 388
    310: PUSHLOCALPAGE
    312: PUSH 4
    318: REF
    320: CALLHLL library(0), library_function(0), 10
    334: PUSHLOCALPAGE
    336: PUSH 3
    342: DUP2
    344: REF
    346: DELETE
    348: PUSH -1
    354: ASSIGN
    356: POP
    358: PUSHLOCALPAGE
    360: PUSH 2
    366: DUP2
    368: REF
    370: DELETE
    372: PUSH -1
    378: ASSIGN
    380: POP
    382: JUMP 466
    388: PUSHLOCALPAGE
    390: PUSH 4
    396: REF
    398: CALLHLL library(0), library_function(0), 10
    412: PUSHLOCALPAGE
    414: PUSH 3
    420: DUP2
    422: REF
    424: DELETE
    426: PUSH -1
    432: ASSIGN
    434: POP
    436: PUSHLOCALPAGE
    438: PUSH 2
    444: DUP2
    446: REF
    448: DELETE
    450: PUSH -1
    456: ASSIGN
    458: POP
    460: JUMP 54
    466: PUSHLOCALPAGE
    468: PUSH 5
    474: DUP2
    476: REF
    478: DELETE
    480: DUP2
    482: NEW struct(0), -1
    492: ASSIGN
    494: POP
    496: POP
    498: POP
    500: RETURN
    502: ENDFUNC f
    |}]

let%expect_test "foreach over a new array" =
  let test version =
    compile_test ~ain_version:(version, 0)
      ~hlls:
        [
          ( "Array.hll",
            "void Free(ref array<hll_param> self);\n\
             int Numof(ref array<hll_param> self);" );
        ]
      ~print:(fun ain ->
        let f = Option.value_exn (Ain.get_function ain "f") in
        List.iter f.vars ~f:(fun v -> Stdio.print_endline v.name);
        print_function "f" ain)
      {|
      array<int> g() { array<int> a; return a; }
      void f() {
        foreach (x : g()) {
          if (x) break;
        }
      }
    |}
  in
  test 11;
  test 12;
  [%expect
    {|
    <dummy : 右辺値参照化用>
    <dummy : foreach文のインデックス>
    x
    <void>
    <dummy : foreach文のコンテナ>
    058: FUNC f
    064: CALLFUNC g
    070: PUSHLOCALPAGE
    072: PUSH 0
    078: REF
    080: CHECKUDO
    082: PUSHLOCALPAGE
    084: SWAP
    086: PUSH 0
    092: SWAP
    094: ASSIGN
    096: PUSHLOCALPAGE
    098: PUSH 4
    104: REF
    106: CHECKUDO
    108: PUSHLOCALPAGE
    110: SWAP
    112: PUSH 4
    118: SWAP
    120: ASSIGN
    122: SP_INC
    124: PUSHLOCALPAGE
    126: PUSH 1
    132: PUSH -1
    138: ASSIGN
    140: POP
    142: SH_LOCALDELETE <dummy : 右辺値参照化用>
    148: PUSHLOCALPAGE
    150: PUSH 1
    156: INC
    158: PUSHLOCALPAGE
    160: PUSH 1
    166: REF
    168: PUSHLOCALPAGE
    170: PUSH 4
    176: REF
    178: CALLHLL library(0), library_function(1), 10
    192: LT
    194: IFZ 264
    200: PUSHLOCALPAGE
    202: PUSH 2
    208: PUSHLOCALPAGE
    210: PUSH 4
    216: REF
    218: PUSHLOCALPAGE
    220: PUSH 1
    226: REF
    228: R_ASSIGN
    230: POP
    232: POP
    234: PUSHLOCALPAGE
    236: PUSH 2
    242: REFREF
    244: REF
    246: IFZ 258
    252: JUMP 264
    258: JUMP 148
    264: SH_LOCALDELETE <dummy : foreach文のコンテナ>
    270: RETURN
    272: ENDFUNC f
    <dummy : foreach文のインデックス>
    x
    <void>
    <dummy : foreach文のコンテナ>
    058: FUNC f
    064: CALLFUNC g
    070: PUSHLOCALPAGE
    072: PUSH 3
    078: REF
    080: DELETE
    082: PUSHLOCALPAGE
    084: SWAP
    086: PUSH 3
    092: SWAP
    094: ASSIGN
    096: POP
    098: PUSHLOCALPAGE
    100: PUSH 0
    106: PUSH -1
    112: ASSIGN
    114: POP
    116: PUSHLOCALPAGE
    118: PUSH 0
    124: INC
    126: PUSHLOCALPAGE
    128: PUSH 0
    134: REF
    136: PUSHLOCALPAGE
    138: PUSH 3
    144: REF
    146: CALLHLL library(0), library_function(1), 10
    160: LT
    162: IFZ 238
    168: PUSHLOCALPAGE
    170: PUSH 1
    176: PUSHLOCALPAGE
    178: PUSH 3
    184: REF
    186: PUSHLOCALPAGE
    188: PUSH 0
    194: REF
    196: R_ASSIGN
    198: POP
    200: POP
    202: PUSHLOCALPAGE
    204: PUSH 1
    210: REFREF
    212: REF
    214: IFNZ 226
    220: JUMP 232
    226: JUMP 238
    232: JUMP 116
    238: PUSHLOCALPAGE
    240: PUSH 3
    246: DUP2
    248: REF
    250: DELETE
    252: PUSH -1
    258: ASSIGN
    260: POP
    262: RETURN
    264: ENDFUNC f
    |}]

let%expect_test "v12 lifetime of array literals" =
  compile_test ~ain_version:(12, 0)
    ~hlls:
      [
        ( "Array.hll",
          "void Free(ref array<hll_param> self);\n\
           int Numof(ref array<hll_param> self);\n\
           void PushBack(ref array<hll_param> self, hll_param Value);" );
      ]
    ~print:(print_function "f")
    {|
    void g(ref array<int> a) {}
    void f(int n) {
      if (n) {
        g([1]);
      }
      foreach (x : [2]) {
        if (x) continue;
      }
    }
  |};
  [%expect
    {|
    014: FUNC f
    020: PUSHLOCALPAGE
    022: PUSH 0
    028: REF
    030: IFNZ 42
    036: JUMP 120
    042: PUSHLOCALPAGE
    044: PUSH 1
    050: REF
    052: DUP
    054: CALLHLL library(0), library_function(0), 10
    068: DUP
    070: PUSH 1
    076: CALLHLL library(0), library_function(2), 10
    090: CALLFUNC g
    096: PUSHLOCALPAGE
    098: PUSH 1
    104: REF
    106: CALLHLL library(0), library_function(0), 10
    120: PUSHLOCALPAGE
    122: PUSH 2
    128: REF
    130: DUP
    132: CALLHLL library(0), library_function(0), 10
    146: DUP
    148: PUSH 2
    154: CALLHLL library(0), library_function(2), 10
    168: PUSHLOCALPAGE
    170: PUSH 6
    176: REF
    178: DELETE
    180: PUSHLOCALPAGE
    182: SWAP
    184: PUSH 6
    190: SWAP
    192: ASSIGN
    194: SP_INC
    196: PUSHLOCALPAGE
    198: PUSH 3
    204: PUSH -1
    210: ASSIGN
    212: POP
    214: PUSHLOCALPAGE
    216: PUSH 3
    222: INC
    224: PUSHLOCALPAGE
    226: PUSH 3
    232: REF
    234: PUSHLOCALPAGE
    236: PUSH 6
    242: REF
    244: CALLHLL library(0), library_function(1), 10
    258: LT
    260: IFZ 336
    266: PUSHLOCALPAGE
    268: PUSH 4
    274: PUSHLOCALPAGE
    276: PUSH 6
    282: REF
    284: PUSHLOCALPAGE
    286: PUSH 3
    292: REF
    294: R_ASSIGN
    296: POP
    298: POP
    300: PUSHLOCALPAGE
    302: PUSH 4
    308: REFREF
    310: REF
    312: IFNZ 324
    318: JUMP 330
    324: JUMP 214
    330: JUMP 214
    336: PUSHLOCALPAGE
    338: PUSH 6
    344: DUP2
    346: REF
    348: DELETE
    350: PUSH -1
    356: ASSIGN
    358: POP
    360: PUSHLOCALPAGE
    362: PUSH 2
    368: REF
    370: CALLHLL library(0), library_function(0), 10
    384: RETURN
    386: ENDFUNC f
    |}]

let%expect_test "v11 closures" =
  compile_test ~ain_version:(11, 0)
    ~hlls:
      [
        ( "Array.hll",
          "void Free(ref array<hll_param> self);\n\
           int Numof(ref array<hll_param> self);" );
      ]
    ~print:(fun ain ->
      Ain.function_iter ain ~f:(fun f ->
          if String.is_prefix f.name ~prefix:"<lambda" then
            Stdio.printf "%s: is_closure=%b\n" f.name f.is_closure);
      print_function "<lambda : 4>" ain;
      print_function "<lambda : 5>" ain)
    {|
    delegate void D(int x);
    void f(int a, array<int> v) {
      D d1 = (int x) => void { x = 1; };
      D d2 = (int x) => void { a = x; };
      D d3 = (int x) => void {
        D d4 = (int y) => void { a = y; };
      };
      foreach (e : v) {
        D d5 = (int x) => void { e = x; };
      }
    }
  |};
  [%expect
    {|
    <lambda : 1>: is_closure=false
    <lambda : 2>: is_closure=true
    <lambda : 3>: is_closure=true
    <lambda : 4>: is_closure=true
    <lambda : 5>: is_closure=true
    106: FUNC <lambda : 4>
    112: PUSHLOCALPAGE
    114: X_GETENV
    116: X_GETENV
    118: PUSH 0
    124: PUSHLOCALPAGE
    126: PUSH 0
    132: REF
    134: ASSIGN
    136: POP
    138: RETURN
    140: ENDFUNC <lambda : 4>
    188: FUNC <lambda : 5>
    194: PUSHLOCALPAGE
    196: X_GETENV
    198: PUSH 6
    204: REFREF
    206: PUSHLOCALPAGE
    208: PUSH 0
    214: REF
    216: ASSIGN
    218: POP
    220: RETURN
    222: ENDFUNC <lambda : 5>
    |}]

let%expect_test "placement of lambdas" =
  let test version =
    compile_test ~ain_version:(version, 0)
      {|
      delegate void D();
      void f(int n) {
        n = 1;
        D d = () => void {};
        if (n) {
          d = () => void {};
        }
      }
    |}
  in
  test 11;
  test 12;
  [%expect
    {|
    000: FUNC f
    006: JUMP 26
    012: FUNC <lambda : 1>
    018: RETURN
    020: ENDFUNC <lambda : 1>
    026: JUMP 46
    032: FUNC <lambda : 2>
    038: RETURN
    040: ENDFUNC <lambda : 2>
    046: PUSHLOCALPAGE
    048: PUSH 0
    054: PUSH 1
    060: ASSIGN
    062: POP
    064: PUSHLOCALPAGE
    066: PUSH 1
    072: REF
    074: PUSH -1
    080: PUSH 2
    086: DG_NEW_FROM_METHOD
    088: DG_ASSIGN
    090: DELETE
    092: PUSHLOCALPAGE
    094: PUSH 0
    100: REF
    102: IFZ 136
    108: PUSHLOCALPAGE
    110: PUSH 1
    116: REF
    118: PUSH -1
    124: PUSH 3
    130: DG_NEW_FROM_METHOD
    132: DG_ASSIGN
    134: DELETE
    136: RETURN
    138: ENDFUNC f
    144: EOF test.jaf
    150: FUNC NULL
    156: EOF
    000: FUNC f
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: PUSH 1
    020: ASSIGN
    022: POP
    024: JUMP 44
    030: FUNC <lambda : 1>
    036: RETURN
    038: ENDFUNC <lambda : 1>
    044: PUSHLOCALPAGE
    046: PUSH 1
    052: REF
    054: PUSH -1
    060: PUSH 2
    066: DG_NEW_FROM_METHOD
    068: DG_ASSIGN
    070: DELETE
    072: PUSHLOCALPAGE
    074: PUSH 0
    080: REF
    082: IFNZ 94
    088: JUMP 142
    094: JUMP 114
    100: FUNC <lambda : 2>
    106: RETURN
    108: ENDFUNC <lambda : 2>
    114: PUSHLOCALPAGE
    116: PUSH 1
    122: REF
    124: PUSH -1
    130: PUSH 3
    136: DG_NEW_FROM_METHOD
    138: DG_ASSIGN
    140: DELETE
    142: RETURN
    144: ENDFUNC f
    150: EOF 0
    156: FUNC NULL
    |}]

let%expect_test "v12 arguments of library functions" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "f")
    ~hlls:
      [
        ( "Array.hll",
          "void Free(ref array<hll_param> self);\n\
           int Find(ref array<hll_param> self, hll_func Func);" );
        ("String.hll", "int Length(ref string self);");
        ("Delegate.hll", "void Set(ref unknown_delegate self, hll_func Func);");
      ]
    {|
    delegate void D();
    bool Odd(int x) { return x % 2; }
    void g() {}
    void f(array<string> a, D d) {
      a.Find(&Odd);
      "abc".Length();
      d.Set("g");
    }
  |};
  [%expect
    {|
    056: FUNC f
    062: PUSHLOCALPAGE
    064: PUSH 0
    070: REF
    072: PUSH -1
    078: PUSH 1
    084: CALLHLL library(0), library_function(1), 12
    098: POP
    100: S_PUSH "abc"
    106: PUSHLOCALPAGE
    108: PUSH 2
    114: REF
    116: DELETE
    118: PUSHLOCALPAGE
    120: SWAP
    122: PUSH 2
    128: SWAP
    130: ASSIGN
    132: CALLHLL library(1), library_function(0), -1
    146: PUSHLOCALPAGE
    148: PUSH 2
    154: DUP2
    156: REF
    158: DELETE
    160: PUSH -1
    166: ASSIGN
    168: POP
    170: POP
    172: PUSHLOCALPAGE
    174: PUSH 1
    180: REF
    182: S_PUSH "g"
    188: PUSH -1
    194: SWAP
    196: DG_STR_TO_METHOD delegate(0)
    202: CALLHLL library(2), library_function(0), -1
    216: RETURN
    218: ENDFUNC f
    |}]

let%expect_test "v12 set accessors" =
  compile_test ~ain_version:(12, 0)
    ~print:(fun ain ->
      print_function "C@F" ain;
      print_function "C@RI::get" ain)
    {|
    class S { public: int x; };
    class C {
    public:
      int I { get; set; }
      string Str { get; set; }
      S St { get; set; }
      ref S RS { get; set; }
      ref int RI { get; set; }
      void F(int n, string s, S v);
    };
    void C::F(int n, string s, S v) {
      this.I = n;
      this.Str = s;
      this.St = v;
      this.RS <- v;
      this.RI <- n;
    }
  |};
  [%expect
    {|
    326: FUNC C@F
    332: PUSHSTRUCTPAGE
    334: PUSH 2
    340: PUSHLOCALPAGE
    342: PUSH 0
    348: REF
    350: DUP_X2
    352: CALLMETHOD 1
    358: POP
    360: PUSHSTRUCTPAGE
    362: PUSH 4
    368: PUSHLOCALPAGE
    370: PUSH 1
    376: REF
    378: A_REF
    380: DUP_X2
    382: A_REF
    384: CALLMETHOD 1
    390: DELETE
    392: PUSHSTRUCTPAGE
    394: PUSH 6
    400: PUSHLOCALPAGE
    402: PUSH 2
    408: REF
    410: A_REF
    412: DUP_X2
    414: CALLMETHOD 1
    420: DELETE
    422: PUSHSTRUCTPAGE
    424: PUSH 8
    430: PUSHLOCALPAGE
    432: PUSH 2
    438: REF
    440: CALLMETHOD 1
    446: PUSHSTRUCTPAGE
    448: PUSH 10
    454: PUSHLOCALPAGE
    456: PUSH 0
    462: CALLMETHOD 2
    468: RETURN
    246: FUNC C@RI::get
    252: PUSHSTRUCTPAGE
    254: PUSH 4
    260: REFREF
    262: DUP_U2
    264: SP_INC
    266: RETURN
    268: PUSH -1
    274: PUSH 0
    280: RETURN
    |}]

let%expect_test "v11 set accessors of value properties" =
  compile_test ~ain_version:(11, 0) ~print:(print_function "C@F")
    {|
    class S { public: int x; };
    delegate void D(int a);
    S MakeS() { S s; return s; }
    class C {
    public:
      S St { get; set; }
      D Dg { get; set; }
      void H(int a) {}
      void F();
    };
    void C::F() {
      this.St = MakeS();
      this.Dg = this.H;
    }
  |};
  [%expect
    {|
    182: FUNC C@F
    188: PUSHSTRUCTPAGE
    190: PUSH 3
    196: CALLFUNC MakeS
    202: PUSHLOCALPAGE
    204: PUSH 0
    210: REF
    212: CHECKUDO
    214: PUSHLOCALPAGE
    216: SWAP
    218: PUSH 0
    224: SWAP
    226: ASSIGN
    228: DUP_X2
    230: CALLMETHOD 1
    236: SH_LOCALDELETE <dummy : 右辺値参照化用>
    242: POP
    244: PUSHSTRUCTPAGE
    246: PUSH 5
    252: PUSHSTRUCTPAGE
    254: PUSH 6
    260: DG_NEW_FROM_METHOD
    262: PUSHLOCALPAGE
    264: PUSH 1
    270: REF
    272: CHECKUDO
    274: PUSHLOCALPAGE
    276: SWAP
    278: PUSH 1
    284: SWAP
    286: ASSIGN
    288: DUP_X2
    290: CALLMETHOD 1
    296: SH_LOCALDELETE <dummy : 右辺値参照化用>
    302: POP
    304: RETURN
    |}]

let%expect_test "compound assignment and increment of a property" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "C@F")
    {|
    class C {
    public:
      int I { get; set; }
      string Str { get; set; }
      void F();
    };
    void C::F() {
      this.I += 2;
      this.Str += "a";
      ++this.I;
    }
  |};
  [%expect
    {|
    116: FUNC C@F
    122: PUSHSTRUCTPAGE
    124: PUSH 0
    130: DUP2
    132: POP
    134: PUSH 2
    140: DUP_X2
    142: POP
    144: SWAP
    146: POP
    148: PUSH 1
    154: CALLMETHOD 0
    160: PUSH 2
    166: ADD
    168: DUP_X2
    170: CALLMETHOD 1
    176: POP
    178: PUSHSTRUCTPAGE
    180: PUSH 0
    186: DUP2
    188: POP
    190: PUSH 4
    196: DUP_X2
    198: POP
    200: SWAP
    202: POP
    204: PUSH 3
    210: CALLMETHOD 0
    216: S_PUSH "a"
    222: S_ADD
    224: DUP_X2
    226: A_REF
    228: CALLMETHOD 1
    234: DELETE
    236: PUSHSTRUCTPAGE
    238: PUSH 0
    244: DUP2
    246: DUP2
    248: POP
    250: PUSH 2
    256: DUP_X2
    258: POP
    260: SWAP
    262: POP
    264: PUSH 1
    270: CALLMETHOD 0
    276: PUSH 1
    282: ADD
    284: CALLMETHOD 1
    290: POP
    292: PUSH 1
    298: CALLMETHOD 0
    304: POP
    306: RETURN
    |}]

let%expect_test "assignment through a get accessor" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "C@F")
    {|
    class S { public: int x; };
    class C {
    public:
      S m;
      ref S R { get { return this.m; } }
      void F(S v) { this.R = v; }
    };
  |};
  [%expect
    {|
    030: FUNC C@F
    036: PUSHSTRUCTPAGE
    038: PUSH 1
    044: CALLMETHOD 0
    050: PUSHLOCALPAGE
    052: PUSH 1
    058: REF
    060: DELETE
    062: PUSHLOCALPAGE
    064: SWAP
    066: PUSH 1
    072: SWAP
    074: ASSIGN
    076: PUSHLOCALPAGE
    078: PUSH 0
    084: REF
    086: A_REF
    088: SR_ASSIGN
    090: PUSHLOCALPAGE
    092: PUSH 1
    098: DUP2
    100: REF
    102: DELETE
    104: PUSH -1
    110: ASSIGN
    112: POP
    114: DELETE
    116: RETURN
    |}]

let%expect_test "v12 hooks of a struct property" =
  compile_test ~ain_version:(12, 0)
    ~print:(print_function "C@P::set")
    {|
    class S { public: int x; };
    class C {
    public:
      int n;
      S P {
        get; set;
        preset { this.n = newValue.x; }
        postset { this.n = oldValue.x; }
      }
    };
  |};
  [%expect
    {|
    030: FUNC C@P::set
    036: PUSHSTRUCTPAGE
    038: PUSH 3
    044: PUSHLOCALPAGE
    046: PUSH 0
    052: CALLMETHOD 2
    058: PUSHLOCALPAGE
    060: PUSH 1
    066: DUP2
    068: NEW struct(0), -1
    078: ASSIGN
    080: POP
    082: REF
    084: PUSHSTRUCTPAGE
    086: PUSH 1
    092: REF
    094: SR_ASSIGN
    096: POP
    098: PUSHSTRUCTPAGE
    100: PUSH 1
    106: REF
    108: PUSHLOCALPAGE
    110: PUSH 0
    116: REF
    118: SR_ASSIGN
    120: POP
    122: PUSHSTRUCTPAGE
    124: PUSH 4
    130: PUSHLOCALPAGE
    132: PUSH 1
    138: CALLMETHOD 2
    144: RETURN
    |}]

let%expect_test "event accessors" =
  compile_test ~ain_version:(12, 0)
    ~print:(fun ain ->
      print_function "C@F" ain;
      print_function "C@E::add" ain)
    {|
    delegate void D(int a);
    class C {
    public:
      int n;
      event D E { add; remove; post { this.n = 1; } }
      void H(int a) {}
      void F() { this.E += this.H; this.E -= this.H; }
    };
  |};
  [%expect
    {|
    130: FUNC C@F
    136: PUSHSTRUCTPAGE
    138: PUSH 1
    144: PUSHSTRUCTPAGE
    146: PUSH 4
    152: DG_NEW_FROM_METHOD
    154: CALLMETHOD 1
    160: PUSHSTRUCTPAGE
    162: PUSH 2
    168: PUSHSTRUCTPAGE
    170: PUSH 4
    176: DG_NEW_FROM_METHOD
    178: CALLMETHOD 1
    184: RETURN
    000: FUNC C@E::add
    006: PUSHSTRUCTPAGE
    008: PUSH 1
    014: REF
    016: PUSHLOCALPAGE
    018: PUSH 0
    024: REF
    026: A_REF
    028: DG_PLUSA
    030: DELETE
    032: PUSHSTRUCTPAGE
    034: PUSH 3
    040: CALLMETHOD 0
    046: RETURN
    |}]

let%expect_test "roots of ?. chains" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "F")
    {|
    class C {
    public:
      int n;
      ref C next;
      ref C Next() { return this.next; }
    };
    void F(ref C c) {
      c?.n;
      c?.next?.n;
      c?.Next()?.n;
    }
  |};
  [%expect
    {|
    030: FUNC F
    036: PUSHLOCALPAGE
    038: PUSH 0
    044: DUP2
    046: REF
    048: PUSH -1
    054: EQUALE
    056: IFNZ 84
    062: REF
    064: PUSH 0
    070: REF
    072: PUSH 0
    078: JUMP 100
    084: POP
    086: POP
    088: PUSH -1
    094: PUSH -1
    100: POP
    102: POP
    104: PUSHLOCALPAGE
    106: PUSH 0
    112: DUP2
    114: REF
    116: PUSH -1
    122: EQUALE
    124: IFNZ 200
    130: REF
    132: PUSH 1
    138: DUP2
    140: REF
    142: PUSH -1
    148: EQUALE
    150: IFNZ 178
    156: REF
    158: PUSH 0
    164: REF
    166: PUSH 0
    172: JUMP 194
    178: POP
    180: POP
    182: PUSH -1
    188: PUSH -1
    194: JUMP 216
    200: POP
    202: POP
    204: PUSH -1
    210: PUSH -1
    216: POP
    218: POP
    220: PUSHLOCALPAGE
    222: PUSH 0
    228: DUP2
    230: REF
    232: PUSH -1
    238: EQUALE
    240: IFNZ 298
    246: REF
    248: PUSH 1
    254: CALLMETHOD 0
    260: PUSHLOCALPAGE
    262: PUSH 1
    268: REF
    270: DELETE
    272: PUSHLOCALPAGE
    274: SWAP
    276: PUSH 1
    282: SWAP
    284: ASSIGN
    286: PUSH 0
    292: JUMP 314
    298: POP
    300: POP
    302: PUSH -1
    308: PUSH -1
    314: PUSH -1
    320: EQUALE
    322: IFNZ 334
    328: JUMP 342
    334: POP
    336: PUSH -1
    342: DUP
    344: PUSH -1
    350: EQUALE
    352: IFNZ 378
    358: PUSH 0
    364: REF
    366: PUSH 0
    372: JUMP 392
    378: POP
    380: PUSH -1
    386: PUSH -1
    392: PUSHLOCALPAGE
    394: PUSH 1
    400: DUP2
    402: REF
    404: DELETE
    406: PUSH -1
    412: ASSIGN
    414: POP
    416: POP
    418: POP
    420: RETURN
    422: ENDFUNC F
    |}]

let%expect_test "values of ?. chains" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "F")
    ~hlls:
      [
        ( "Array.hll",
          "void Free(ref array<hll_param> self);\n\
           ref hll_param Last(ref array<hll_param> self);" );
      ]
    {|
    class C {
    public:
      string s;
      array<int> a;
      ref C next;
    };
    void F(ref C c, ref C d) {
      string s = c?.s ?? "";
      int i = c?.a.Last() ?? 1;
      int j = c?.a.Last() ?? d?.a.Last() ?? 2;
      bool b = c?.s === NULL;
      ref C r = c?.next;
    }
  |};
  [%expect
    {|
    000: FUNC F
    006: PUSHLOCALPAGE
    008: PUSH 2
    014: REF
    016: PUSHLOCALPAGE
    018: PUSH 0
    024: DUP2
    026: REF
    028: PUSH -1
    034: EQUALE
    036: IFNZ 100
    042: REF
    044: PUSH 0
    050: REF
    052: DUP
    054: PUSH -1
    060: EQUALE
    062: IFNZ 80
    068: PUSH 0
    074: JUMP 94
    080: POP
    082: PUSH -1
    088: PUSH -1
    094: JUMP 116
    100: POP
    102: POP
    104: PUSH -1
    110: PUSH -1
    116: PUSH -1
    122: EQUALE
    124: IFZ 164
    130: DELETE
    132: S_PUSH ""
    138: PUSHLOCALPAGE
    140: PUSH 3
    146: REF
    148: DELETE
    150: PUSHLOCALPAGE
    152: SWAP
    154: PUSH 3
    160: SWAP
    162: ASSIGN
    164: A_REF
    166: S_ASSIGN
    168: PUSHLOCALPAGE
    170: PUSH 3
    176: DUP2
    178: REF
    180: DELETE
    182: PUSH -1
    188: ASSIGN
    190: POP
    192: DELETE
    194: PUSHLOCALPAGE
    196: PUSH 4
    202: PUSHLOCALPAGE
    204: PUSH 0
    210: DUP2
    212: REF
    214: PUSH -1
    220: EQUALE
    222: IFNZ 338
    228: REF
    230: PUSH 1
    236: REF
    238: CALLHLL library(0), library_function(1), 10
    252: PUSHLOCALPAGE
    254: PUSH 5
    260: REF
    262: DELETE
    264: PUSHLOCALPAGE
    266: DUP_X2
    268: POP
    270: PUSH 5
    276: DUP_X2
    278: POP
    280: R_ASSIGN
    282: DUP_U2
    284: PUSH -1
    290: EQUALE
    292: IFNZ 310
    298: PUSH 0
    304: JUMP 332
    310: POP
    312: POP
    314: PUSH -1
    320: PUSH -1
    326: PUSH -1
    332: JUMP 360
    338: POP
    340: POP
    342: PUSH -1
    348: PUSH -1
    354: PUSH -1
    360: PUSH -1
    366: EQUALE
    368: IFZ 408
    374: POP
    376: POP
    378: PUSH 1
    384: PUSHLOCALPAGE
    386: SWAP
    388: PUSH 7
    394: SWAP
    396: ASSIGN
    398: POP
    400: PUSHLOCALPAGE
    402: PUSH 7
    408: REF
    410: ASSIGN
    412: PUSHLOCALPAGE
    414: PUSH 5
    420: DUP2
    422: REF
    424: DELETE
    426: PUSH -1
    432: ASSIGN
    434: POP
    436: POP
    438: PUSHLOCALPAGE
    440: PUSH 8
    446: PUSHLOCALPAGE
    448: PUSH 0
    454: DUP2
    456: REF
    458: PUSH -1
    464: EQUALE
    466: IFNZ 582
    472: REF
    474: PUSH 1
    480: REF
    482: CALLHLL library(0), library_function(1), 10
    496: PUSHLOCALPAGE
    498: PUSH 9
    504: REF
    506: DELETE
    508: PUSHLOCALPAGE
    510: DUP_X2
    512: POP
    514: PUSH 9
    520: DUP_X2
    522: POP
    524: R_ASSIGN
    526: DUP_U2
    528: PUSH -1
    534: EQUALE
    536: IFNZ 554
    542: PUSH 0
    548: JUMP 576
    554: POP
    556: POP
    558: PUSH -1
    564: PUSH -1
    570: PUSH -1
    576: JUMP 604
    582: POP
    584: POP
    586: PUSH -1
    592: PUSH -1
    598: PUSH -1
    604: PUSH -1
    610: EQUALE
    612: IFZ 854
    618: POP
    620: POP
    622: PUSHLOCALPAGE
    624: PUSH 1
    630: DUP2
    632: REF
    634: PUSH -1
    640: EQUALE
    642: IFNZ 758
    648: REF
    650: PUSH 1
    656: REF
    658: CALLHLL library(0), library_function(1), 10
    672: PUSHLOCALPAGE
    674: PUSH 11
    680: REF
    682: DELETE
    684: PUSHLOCALPAGE
    686: DUP_X2
    688: POP
    690: PUSH 11
    696: DUP_X2
    698: POP
    700: R_ASSIGN
    702: DUP_U2
    704: PUSH -1
    710: EQUALE
    712: IFNZ 730
    718: PUSH 0
    724: JUMP 752
    730: POP
    732: POP
    734: PUSH -1
    740: PUSH -1
    746: PUSH -1
    752: JUMP 780
    758: POP
    760: POP
    762: PUSH -1
    768: PUSH -1
    774: PUSH -1
    780: PUSH -1
    786: EQUALE
    788: IFZ 828
    794: POP
    796: POP
    798: PUSH 2
    804: PUSHLOCALPAGE
    806: SWAP
    808: PUSH 13
    814: SWAP
    816: ASSIGN
    818: POP
    820: PUSHLOCALPAGE
    822: PUSH 13
    828: REF
    830: PUSHLOCALPAGE
    832: SWAP
    834: PUSH 14
    840: SWAP
    842: ASSIGN
    844: POP
    846: PUSHLOCALPAGE
    848: PUSH 14
    854: REF
    856: ASSIGN
    858: PUSHLOCALPAGE
    860: PUSH 11
    866: DUP2
    868: REF
    870: DELETE
    872: PUSH -1
    878: ASSIGN
    880: POP
    882: PUSHLOCALPAGE
    884: PUSH 9
    890: DUP2
    892: REF
    894: DELETE
    896: PUSH -1
    902: ASSIGN
    904: POP
    906: POP
    908: PUSHLOCALPAGE
    910: PUSH 15
    916: PUSHLOCALPAGE
    918: PUSH 0
    924: DUP2
    926: REF
    928: PUSH -1
    934: EQUALE
    936: IFNZ 1000
    942: REF
    944: PUSH 0
    950: REF
    952: DUP
    954: PUSH -1
    960: EQUALE
    962: IFNZ 980
    968: PUSH 0
    974: JUMP 994
    980: POP
    982: PUSH -1
    988: PUSH -1
    994: JUMP 1016
    1000: POP
    1002: POP
    1004: PUSH -1
    1010: PUSH -1
    1016: SWAP
    1018: POP
    1020: PUSH -1
    1026: EQUALE
    1028: ITOB
    1030: ASSIGN
    1032: POP
    1034: PUSHLOCALPAGE
    1036: PUSH 16
    1042: DUP2
    1044: REF
    1046: DELETE
    1048: PUSHLOCALPAGE
    1050: PUSH 0
    1056: DUP2
    1058: REF
    1060: PUSH -1
    1066: EQUALE
    1068: IFNZ 1096
    1074: REF
    1076: PUSH 2
    1082: REF
    1084: PUSH 0
    1090: JUMP 1112
    1096: POP
    1098: POP
    1100: PUSH -1
    1106: PUSH -1
    1112: PUSH -1
    1118: EQUALE
    1120: IFNZ 1132
    1126: JUMP 1140
    1132: POP
    1134: PUSH -1
    1140: ASSIGN
    1142: SP_INC
    1144: RETURN
    1146: ENDFUNC F
    |}]

let%expect_test "?? of references" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "F")
    ~hlls:
      [
        ( "Array.hll",
          "void Free(ref array<hll_param> self);\n\
           ref hll_param Last(ref array<hll_param> self);" );
      ]
    {|
    class C { public: int n; };
    void F(ref C c, ref C d, array<int> a) {
      int n = (c ?? d).n;
      int m = a.Last() ?? 3;
    }
  |};
  [%expect
    {|
    000: FUNC F
    006: PUSHLOCALPAGE
    008: PUSH 3
    014: PUSHLOCALPAGE
    016: PUSH 0
    022: REF
    024: DUP
    026: PUSH -1
    032: EQUALE
    034: IFZ 52
    040: POP
    042: PUSHLOCALPAGE
    044: PUSH 1
    050: REF
    052: PUSH 0
    058: REF
    060: ASSIGN
    062: POP
    064: PUSHLOCALPAGE
    066: PUSH 4
    072: PUSHLOCALPAGE
    074: PUSH 2
    080: REF
    082: CALLHLL library(0), library_function(1), 10
    096: PUSHLOCALPAGE
    098: PUSH 5
    104: REF
    106: DELETE
    108: PUSHLOCALPAGE
    110: DUP_X2
    112: POP
    114: PUSH 5
    120: DUP_X2
    122: POP
    124: R_ASSIGN
    126: DUP_U2
    128: PUSH -1
    134: EQUALE
    136: IFZ 176
    142: POP
    144: POP
    146: PUSH 3
    152: PUSHLOCALPAGE
    154: SWAP
    156: PUSH 7
    162: SWAP
    164: ASSIGN
    166: POP
    168: PUSHLOCALPAGE
    170: PUSH 7
    176: REF
    178: ASSIGN
    180: PUSHLOCALPAGE
    182: PUSH 5
    188: DUP2
    190: REF
    192: DELETE
    194: PUSH -1
    200: ASSIGN
    202: POP
    204: POP
    206: RETURN
    208: ENDFUNC F
    |}]

let%expect_test "null-conditional assignments" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "C@F")
    {|
    delegate void D();
    void H() {}
    class C {
    public:
      int n;
      ref C next;
      D d;
      int P { get; set; }
      void F(ref C c, ref C o);
    };
    void C::F(ref C c, ref C o) {
      c?.n = 1;
      c?.P = 2;
      c?.d += &H;
      c?.next <- o;
    }
  |};
  [%expect
    {|
    070: FUNC C@F
    076: PUSHLOCALPAGE
    078: PUSH 0
    084: DUP2
    086: REF
    088: PUSH -1
    094: EQUALE
    096: IFNZ 122
    102: REF
    104: PUSH 0
    110: PUSH 0
    116: JUMP 144
    122: POP
    124: POP
    126: PUSH -1
    132: PUSH -1
    138: PUSH -1
    144: PUSH -1
    150: EQUALE
    152: IFNZ 172
    158: PUSH 1
    164: ASSIGN
    166: JUMP 182
    172: POP
    174: POP
    176: PUSH 1
    182: POP
    184: PUSHLOCALPAGE
    186: PUSH 0
    192: DUP2
    194: REF
    196: PUSH -1
    202: EQUALE
    204: IFNZ 224
    210: REF
    212: PUSH 0
    218: JUMP 240
    224: POP
    226: POP
    228: PUSH -1
    234: PUSH -1
    240: PUSH -1
    246: EQUALE
    248: IFNZ 280
    254: PUSH 3
    260: PUSH 2
    266: DUP_X2
    268: CALLMETHOD 1
    274: JUMP 288
    280: POP
    282: PUSH 2
    288: POP
    290: PUSHLOCALPAGE
    292: PUSH 0
    298: DUP2
    300: REF
    302: PUSH -1
    308: EQUALE
    310: IFNZ 336
    316: REF
    318: PUSH 2
    324: PUSH 0
    330: JUMP 358
    336: POP
    338: POP
    340: PUSH -1
    346: PUSH -1
    352: PUSH -1
    358: PUSH -1
    364: EQUALE
    366: IFNZ 400
    372: REF
    374: PUSH 1
    380: PUSH -1
    386: SWAP
    388: DG_NEW_FROM_METHOD
    390: DG_PLUSA
    392: DELETE
    394: JUMP 422
    400: POP
    402: POP
    404: PUSH 1
    410: PUSH -1
    416: SWAP
    418: DG_NEW_FROM_METHOD
    420: DELETE
    422: PUSHLOCALPAGE
    424: PUSH 0
    430: DUP2
    432: REF
    434: PUSH -1
    440: EQUALE
    442: IFNZ 468
    448: REF
    450: PUSH 1
    456: PUSH 0
    462: JUMP 490
    468: POP
    470: POP
    472: PUSH -1
    478: PUSH -1
    484: PUSH -1
    490: PUSH -1
    496: EQUALE
    498: IFNZ 532
    504: DUP2
    506: REF
    508: PUSHLOCALPAGE
    510: PUSH 1
    516: REF
    518: SWAP
    520: DELETE
    522: ASSIGN
    524: SP_INC
    526: JUMP 536
    532: POP
    534: POP
    536: RETURN
    |}]

let interface_hlls =
  [
    ( "Array.hll",
      "void Free(ref array<hll_param> self);\n\
       void Alloc(ref array<hll_param> self, int n1, int n2, int n3, int n4);\n\
       int Numof(ref array<hll_param> self);" );
  ]

let%expect_test "negated is pattern" =
  compile_test ~ain_version:(12, 0) ~hlls:interface_hlls
    ~print:(print_function "F")
    {|
    interface I { int M(); };
    class C implements I { public: int M() { return 1; } };
    int F(ref I i) {
      if (!(i is C c)) return 0;
      return c.M();
    }
  |};
  [%expect
    {|
    022: FUNC F
    028: PUSHLOCALPAGE
    030: PUSH 0
    036: REF
    038: X_ICAST struct(1)
    044: POP
    046: PUSHLOCALPAGE
    048: DUP_X2
    050: POP
    052: PUSH 2
    058: DUP_X2
    060: POP
    062: R_ASSIGN
    064: POP
    066: DUP
    068: SP_INC
    070: PUSH -1
    076: NOTE
    078: IFNZ 92
    084: PUSH 0
    090: RETURN
    092: PUSHLOCALPAGE
    094: PUSH 2
    100: REFREF
    102: POP
    104: PUSH 2
    110: CALLMETHOD 0
    116: RETURN
    118: PUSH 0
    124: RETURN
    126: ENDFUNC F
    |}]

let%expect_test "interface conversions and casts" =
  compile_test ~ain_version:(12, 0) ~hlls:interface_hlls
    ~print:(fun ain ->
      print_function "C@0" ain;
      print_function "F" ain)
    {|
    interface I { int M(); };
    interface J { int P { get; set; } };
    class C implements I, J {
    public:
      int M() { return 1; }
      int P { get; set; }
    };
    void F(ref C c, ref I i) {
      ref J j = c;
      j <- c as J;
      j <- i as J;
      var d = i as C;
      d.M();
      ref C e = i as C;
      i.M();
      j.P += 2;
    }
  |};
  [%expect
    {|
    454: FUNC C@0
    460: PUSHSTRUCTPAGE
    462: PUSH 0
    468: REF
    470: DUP
    472: PUSH 3
    478: PUSH -1
    484: PUSH -1
    490: PUSH -1
    496: CALLHLL library(0), library_function(1), 10
    510: DUP
    512: PUSH 0
    518: PUSH 4
    524: ASSIGN
    526: POP
    528: DUP
    530: PUSH 1
    536: PUSH 5
    542: ASSIGN
    544: POP
    546: DUP
    548: PUSH 2
    554: PUSH 6
    560: ASSIGN
    562: POP
    564: POP
    566: RETURN
    078: FUNC F
    084: PUSHLOCALPAGE
    086: PUSH 3
    092: DUP2
    094: REF
    096: DELETE
    098: PUSHLOCALPAGE
    100: PUSH 0
    106: REF
    108: PUSH 1
    114: R_ASSIGN
    116: POP
    118: SP_INC
    120: PUSHLOCALPAGE
    122: PUSH 3
    128: DUP2
    130: REF
    132: PUSHLOCALPAGE
    134: PUSH 0
    140: REF
    142: X_ICAST struct(1)
    148: POP
    150: DUP_X2
    152: POP
    154: DUP_X2
    156: POP
    158: DELETE
    160: R_ASSIGN
    162: POP
    164: SP_INC
    166: PUSHLOCALPAGE
    168: PUSH 3
    174: DUP2
    176: REF
    178: PUSHLOCALPAGE
    180: PUSH 1
    186: REF
    188: X_ICAST struct(1)
    194: POP
    196: DUP_X2
    198: POP
    200: DUP_X2
    202: POP
    204: DELETE
    206: R_ASSIGN
    208: POP
    210: SP_INC
    212: PUSHLOCALPAGE
    214: PUSH 5
    220: DUP2
    222: REF
    224: DELETE
    226: PUSHLOCALPAGE
    228: PUSH 1
    234: REF
    236: X_ICAST struct(2)
    242: POP
    244: R_ASSIGN
    246: POP
    248: SP_INC
    250: PUSHLOCALPAGE
    252: PUSH 5
    258: REFREF
    260: POP
    262: PUSH 4
    268: CALLMETHOD 0
    274: POP
    276: PUSHLOCALPAGE
    278: PUSH 7
    284: DUP2
    286: REF
    288: DELETE
    290: PUSHLOCALPAGE
    292: PUSH 1
    298: REF
    300: X_ICAST struct(2)
    306: POP
    308: POP
    310: ASSIGN
    312: SP_INC
    314: PUSHLOCALPAGE
    316: PUSH 1
    322: REFREF
    324: DUP_U2
    326: PUSH 0
    332: REF
    334: SWAP
    336: PUSH 0
    342: ADD
    344: REF
    346: CALLMETHOD 0
    352: POP
    354: PUSHLOCALPAGE
    356: PUSH 3
    362: REFREF
    364: DUP2
    366: DUP_U2
    368: PUSH 0
    374: REF
    376: SWAP
    378: PUSH 1
    384: ADD
    386: REF
    388: DUP_X2
    390: POP
    392: SWAP
    394: DUP_U2
    396: PUSH 0
    402: REF
    404: SWAP
    406: PUSH 0
    412: ADD
    414: REF
    416: CALLMETHOD 0
    422: PUSH 2
    428: ADD
    430: DUP_X2
    432: CALLMETHOD 1
    438: POP
    440: RETURN
    442: ENDFUNC F
    |}]

let%expect_test "?. chains of interfaces" =
  compile_test ~ain_version:(12, 0) ~hlls:interface_hlls
    ~print:(print_function "F")
    {|
    interface I { int M(); };
    class C implements I {
    public:
      int M() { return 1; }
      ref I Self() { return this; }
      ref I Item { get; set; }
      array<ref I> items;
    };
    void F(ref C c, ref I i) {
      i?.M();
      c.items[0]?.M();
      (i as C)?.M();
      c.Self()?.M();
      bool b = c?.Item === NULL;
    }
  |};
  [%expect
    {|
    130: FUNC F
    136: PUSHLOCALPAGE
    138: PUSH 1
    144: DUP2
    146: REF
    148: PUSH -1
    154: EQUALE
    156: IFNZ 204
    162: REFREF
    164: DUP_U2
    166: PUSH 0
    172: REF
    174: SWAP
    176: PUSH 0
    182: ADD
    184: REF
    186: CALLMETHOD 0
    192: PUSH 0
    198: JUMP 220
    204: POP
    206: POP
    208: PUSH -1
    214: PUSH -1
    220: POP
    222: POP
    224: PUSHLOCALPAGE
    226: PUSH 0
    232: REF
    234: PUSH 3
    240: REF
    242: PUSH 0
    248: PUSH 2
    254: MUL
    256: DUP2
    258: REF
    260: PUSH -1
    266: EQUALE
    268: IFNZ 316
    274: REFREF
    276: DUP_U2
    278: PUSH 0
    284: REF
    286: SWAP
    288: PUSH 0
    294: ADD
    296: REF
    298: CALLMETHOD 0
    304: PUSH 0
    310: JUMP 332
    316: POP
    318: POP
    320: PUSH -1
    326: PUSH -1
    332: POP
    334: POP
    336: PUSHLOCALPAGE
    338: PUSH 1
    344: REF
    346: X_ICAST struct(1)
    352: PUSH -1
    358: EQUALE
    360: IFNZ 392
    366: POP
    368: PUSH 2
    374: CALLMETHOD 0
    380: PUSH 0
    386: JUMP 408
    392: POP
    394: POP
    396: PUSH -1
    402: PUSH -1
    408: POP
    410: POP
    412: PUSHLOCALPAGE
    414: PUSH 0
    420: REF
    422: PUSH 3
    428: CALLMETHOD 0
    434: PUSHLOCALPAGE
    436: PUSH 3
    442: REF
    444: DELETE
    446: PUSHLOCALPAGE
    448: DUP_X2
    450: POP
    452: PUSH 3
    458: DUP_X2
    460: POP
    462: R_ASSIGN
    464: DUP_U2
    466: PUSH -1
    472: EQUALE
    474: IFNZ 520
    480: DUP_U2
    482: PUSH 0
    488: REF
    490: SWAP
    492: PUSH 0
    498: ADD
    500: REF
    502: CALLMETHOD 0
    508: PUSH 0
    514: JUMP 536
    520: POP
    522: POP
    524: PUSH -1
    530: PUSH -1
    536: PUSHLOCALPAGE
    538: PUSH 3
    544: DUP2
    546: REF
    548: DELETE
    550: PUSH -1
    556: ASSIGN
    558: POP
    560: POP
    562: POP
    564: PUSHLOCALPAGE
    566: PUSH 5
    572: PUSHLOCALPAGE
    574: PUSH 0
    580: DUP2
    582: REF
    584: PUSH -1
    590: EQUALE
    592: IFNZ 618
    598: REF
    600: PUSH 0
    606: PUSH 0
    612: JUMP 640
    618: POP
    620: POP
    622: PUSH -1
    628: PUSH -1
    634: PUSH -1
    640: PUSH -1
    646: EQUALE
    648: IFNZ 704
    654: POP
    656: PUSH 4
    662: CALLMETHOD 0
    668: PUSHLOCALPAGE
    670: PUSH 6
    676: REF
    678: DELETE
    680: PUSHLOCALPAGE
    682: DUP_X2
    684: POP
    686: PUSH 6
    692: DUP_X2
    694: POP
    696: R_ASSIGN
    698: JUMP 720
    704: POP
    706: POP
    708: PUSH -1
    714: PUSH 0
    720: POP
    722: PUSH -1
    728: EQUALE
    730: ITOB
    732: ASSIGN
    734: PUSHLOCALPAGE
    736: PUSH 6
    742: DUP2
    744: REF
    746: DELETE
    748: PUSH -1
    754: ASSIGN
    756: POP
    758: POP
    760: RETURN
    762: ENDFUNC F
    |}]

let%expect_test "functions of an enum" =
  compile_test ~ain_version:(12, 0)
    ~hlls:
      [
        ( "Array.hll",
          "void Alloc(ref array<hll_param> self, int n1, int n2, int n3, int \
           n4);" );
      ]
    ~print:(fun ain ->
      List.iter
        [ "E@String"; "E::Parse"; "E::GetList"; "E::IsExist"; "E::Numof"; "F" ]
        ~f:(fun name -> print_function name ain))
    {|
    enum E { A, B = 5 };
    void F(string s) {
      E e = E::Parse(s) ?? E::B;
      bool b = E::Parse(1) === NULL;
    }
  |};
  [%expect
    {|
    170: FUNC E@String
    176: PUSHLOCALPAGE
    178: PUSH 0
    184: REF
    186: DUP
    188: PUSH 0
    194: EQUALE
    196: IFZ 212
    202: POP
    204: S_PUSH "A"
    210: RETURN
    212: DUP
    214: PUSH 5
    220: EQUALE
    222: IFZ 238
    228: POP
    230: S_PUSH "B"
    236: RETURN
    238: POP
    240: S_PUSH ""
    246: RETURN
    248: ENDFUNC E@String
    254: FUNC E::Parse
    260: PUSHLOCALPAGE
    262: PUSH 0
    268: REF
    270: DUP
    272: A_REF
    274: S_PUSH "A"
    280: S_EQUALE
    282: IFZ 304
    288: POP
    290: PUSH 0
    296: PUSH 0
    302: RETURN
    304: DUP
    306: A_REF
    308: S_PUSH "B"
    314: S_EQUALE
    316: IFZ 338
    322: POP
    324: PUSH 5
    330: PUSH 0
    336: RETURN
    338: POP
    340: PUSH -1
    346: PUSH -1
    352: RETURN
    354: ENDFUNC E::Parse
    360: FUNC E::Parse
    366: PUSHLOCALPAGE
    368: PUSH 0
    374: REF
    376: DUP
    378: PUSH 0
    384: EQUALE
    386: IFZ 400
    392: PUSH 0
    398: RETURN
    400: DUP
    402: PUSH 5
    408: EQUALE
    410: IFZ 424
    416: PUSH 0
    422: RETURN
    424: POP
    426: PUSH -1
    432: PUSH -1
    438: RETURN
    440: ENDFUNC E::Parse
    446: FUNC E::GetList
    452: PUSHLOCALPAGE
    454: PUSH 0
    460: REF
    462: DUP
    464: PUSH 2
    470: PUSH -1
    476: PUSH -1
    482: PUSH -1
    488: CALLHLL library(0), library_function(0), 92
    502: DUP
    504: PUSH 0
    510: PUSH 0
    516: ASSIGN
    518: POP
    520: DUP
    522: PUSH 1
    528: PUSH 5
    534: ASSIGN
    536: POP
    538: DUP
    540: SP_INC
    542: RETURN
    544: ENDFUNC E::GetList
    550: FUNC E::IsExist
    556: PUSHLOCALPAGE
    558: PUSH 0
    564: REF
    566: DUP
    568: PUSH 0
    574: EQUALE
    576: IFZ 592
    582: POP
    584: PUSH 1
    590: RETURN
    592: DUP
    594: PUSH 5
    600: EQUALE
    602: IFZ 618
    608: POP
    610: PUSH 1
    616: RETURN
    618: POP
    620: PUSH 0
    626: RETURN
    628: ENDFUNC E::IsExist
    634: FUNC E::Numof
    640: PUSH 2
    646: RETURN
    648: ENDFUNC E::Numof
    000: FUNC F
    006: PUSHLOCALPAGE
    008: PUSH 1
    014: PUSHLOCALPAGE
    016: PUSH 0
    022: REF
    024: A_REF
    026: CALLFUNC E::Parse
    032: PUSH -1
    038: EQUALE
    040: IFZ 54
    046: POP
    048: PUSH 5
    054: ASSIGN
    056: POP
    058: PUSHLOCALPAGE
    060: PUSH 2
    066: PUSH 1
    072: CALLFUNC E::Parse
    078: PUSH -1
    084: EQUALE
    086: IFNZ 122
    092: PUSHLOCALPAGE
    094: SWAP
    096: PUSH 3
    102: SWAP
    104: ASSIGN
    106: POP
    108: PUSHLOCALPAGE
    110: PUSH 3
    116: JUMP 136
    122: POP
    124: PUSH -1
    130: PUSH 0
    136: PUSH -1
    142: PUSH 0
    148: R_EQUALE
    150: ITOB
    152: ASSIGN
    154: POP
    156: RETURN
    158: ENDFUNC F
    |}]

let%expect_test "?. chains of members of references to scalars" =
  compile_test ~ain_version:(12, 0) ~print:(print_function "F")
    {|
    class C { public: ref int rn; };
    void F(ref C p) {
      p?.rn;
      int y = p?.rn ?? 3;
      ref int r = p?.rn;
    }
  |};
  [%expect
    {|
    000: FUNC F
    006: PUSHLOCALPAGE
    008: PUSH 0
    014: DUP2
    016: REF
    018: PUSH -1
    024: EQUALE
    026: IFNZ 98
    032: REF
    034: PUSH 0
    040: REFREF
    042: DUP_U2
    044: PUSH -1
    050: EQUALE
    052: IFNZ 70
    058: PUSH 0
    064: JUMP 92
    070: POP
    072: POP
    074: PUSH -1
    080: PUSH -1
    086: PUSH -1
    092: JUMP 120
    098: POP
    100: POP
    102: PUSH -1
    108: PUSH -1
    114: PUSH -1
    120: POP
    122: POP
    124: POP
    126: PUSHLOCALPAGE
    128: PUSH 1
    134: PUSHLOCALPAGE
    136: PUSH 0
    142: DUP2
    144: REF
    146: PUSH -1
    152: EQUALE
    154: IFNZ 226
    160: REF
    162: PUSH 0
    168: REFREF
    170: DUP_U2
    172: PUSH -1
    178: EQUALE
    180: IFNZ 198
    186: PUSH 0
    192: JUMP 220
    198: POP
    200: POP
    202: PUSH -1
    208: PUSH -1
    214: PUSH -1
    220: JUMP 248
    226: POP
    228: POP
    230: PUSH -1
    236: PUSH -1
    242: PUSH -1
    248: PUSH -1
    254: EQUALE
    256: IFZ 296
    262: POP
    264: POP
    266: PUSH 3
    272: PUSHLOCALPAGE
    274: SWAP
    276: PUSH 2
    282: SWAP
    284: ASSIGN
    286: POP
    288: PUSHLOCALPAGE
    290: PUSH 2
    296: REF
    298: ASSIGN
    300: POP
    302: PUSHLOCALPAGE
    304: PUSH 3
    310: DUP2
    312: REF
    314: DELETE
    316: PUSHLOCALPAGE
    318: PUSH 0
    324: DUP2
    326: REF
    328: PUSH -1
    334: EQUALE
    336: IFNZ 408
    342: REF
    344: PUSH 0
    350: REFREF
    352: DUP_U2
    354: PUSH -1
    360: EQUALE
    362: IFNZ 380
    368: PUSH 0
    374: JUMP 402
    380: POP
    382: POP
    384: PUSH -1
    390: PUSH -1
    396: PUSH -1
    402: JUMP 430
    408: POP
    410: POP
    412: PUSH -1
    418: PUSH -1
    424: PUSH -1
    430: PUSH -1
    436: EQUALE
    438: IFNZ 450
    444: JUMP 466
    450: POP
    452: POP
    454: PUSH -1
    460: PUSH 0
    466: R_ASSIGN
    468: POP
    470: SP_INC
    472: RETURN
    474: ENDFUNC F
    |}]
