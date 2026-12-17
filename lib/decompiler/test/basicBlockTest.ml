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

open Base
open Decompiler

let make_function ?(vars = [||]) ?(return_type = Type.Void) name =
  Ain.Function.
    {
      id = 0;
      address = 0;
      name;
      kind = Normal;
      capture = false;
      return_type;
      vars;
      nr_args = 0;
      crc = 0l;
    }

let decompile_test ?(func = [||]) var_types insns =
  Ain.ain.func <- func;
  let rev_insns = List.rev insns in
  let end_addr = fst (List.hd_exn rev_insns) + 2 in
  let _, code =
    List.fold rev_insns ~init:(end_addr, [])
      ~f:(fun (end_addr, acc) (addr, insn) ->
        (addr, { Loc.txt = insn; addr; end_addr } :: acc))
  in
  let vars =
    Array.of_list_mapi var_types ~f:(fun i type_ ->
        Ain.Variable.
          {
            name = Printf.sprintf "var%d" i;
            save_name = "";
            type_;
            init_val = None;
            group_index = 0;
          })
  in
  let func : CodeSection.function_t =
    {
      func = make_function "testfunc" ~vars;
      name = "testfunc";
      owner = None;
      end_addr;
      code;
      parent = None;
    }
  in
  let bbs = BasicBlock.create ~setter_calls:(SetterCalls.create ()) func in
  Stdio.print_endline ([%show: BasicBlock.t list] bbs)

let%expect_test "return 1 + 2;" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, PUSH 2l);
      (0x00000012, ADD);
      (0x00000014, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 22; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt = (Return (Some (BinaryOp (ADD, (Number 1l), (Number 2l)))));
           addr = 6; end_addr = 22 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 3 && 4;" =
  decompile_test []
    [
      (0x00000006, PUSH 3l);
      (0x0000000C, IFZ 0x2a);
      (0x00000012, PUSH 4l);
      (0x00000018, IFZ 0x2a);
      (0x0000001E, PUSH 1l);
      (0x00000024, JUMP 0x30);
      (0x0000002A, PUSH 0l);
      (0x00000030, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 50; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return (Some (BinaryOp (PSEUDO_LOGAND, (Number 3l), (Number 4l)))));
           addr = 6; end_addr = 50 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 3 || 4;" =
  decompile_test []
    [
      (0x00000006, PUSH 3l);
      (0x0000000C, IFNZ 0x2a);
      (0x00000012, PUSH 4l);
      (0x00000018, IFNZ 0x2a);
      (0x0000001E, PUSH 0l);
      (0x00000024, JUMP 0x30);
      (0x0000002A, PUSH 1l);
      (0x00000030, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 50; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return (Some (BinaryOp (PSEUDO_LOGOR, (Number 3l), (Number 4l)))));
           addr = 6; end_addr = 50 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return (2 && 3) || (4 && 5);" =
  decompile_test []
    [
      (0x00000006, PUSH 2l);
      (0x0000000C, IFZ 0x2a);
      (0x00000012, PUSH 3l);
      (0x00000018, IFZ 0x2a);
      (0x0000001E, PUSH 1l);
      (0x00000024, JUMP 0x30);
      (0x0000002A, PUSH 0l);
      (0x00000030, IFNZ 0x72);
      (0x00000036, PUSH 4l);
      (0x0000003C, IFZ 0x5a);
      (0x00000042, PUSH 5l);
      (0x00000048, IFZ 0x5a);
      (0x0000004E, PUSH 1l);
      (0x00000054, JUMP 0x60);
      (0x0000005A, PUSH 0l);
      (0x00000060, IFNZ 0x72);
      (0x00000066, PUSH 0l);
      (0x0000006C, JUMP 0x78);
      (0x00000072, PUSH 1l);
      (0x00000078, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 122; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (BinaryOp (PSEUDO_LOGOR,
                       (BinaryOp (PSEUDO_LOGAND, (Number 2l), (Number 3l))),
                       (BinaryOp (PSEUDO_LOGAND, (Number 4l), (Number 5l)))))));
           addr = 6; end_addr = 122 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 2; return 3 || 4;" =
  decompile_test []
    [
      (0x00000006, PUSH 2l);
      (0x0000000C, RETURN);
      (0x0000000E, PUSH 3l);
      (0x00000014, IFNZ 0x32);
      (0x0000001A, PUSH 4l);
      (0x00000020, IFNZ 0x32);
      (0x00000026, PUSH 0l);
      (0x0000002C, JUMP 0x38);
      (0x00000032, PUSH 1l);
      (0x00000038, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 58; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return (Some (BinaryOp (PSEUDO_LOGOR, (Number 3l), (Number 4l)))));
           addr = 14; end_addr = 58 };
          { txt = (Return (Some (Number 2l))); addr = 6; end_addr = 14 }]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 1 + (2 && 3);" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, PUSH 2l);
      (0x00000012, IFZ 0x30);
      (0x00000018, PUSH 3l);
      (0x0000001E, IFZ 0x30);
      (0x00000024, PUSH 1l);
      (0x0000002A, JUMP 0x36);
      (0x00000030, PUSH 0l);
      (0x00000036, ADD);
      (0x00000038, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 58; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (BinaryOp (ADD, (Number 1l),
                       (BinaryOp (PSEUDO_LOGAND, (Number 2l), (Number 3l)))))));
           addr = 6; end_addr = 58 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 1 + (2 || 3);" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, PUSH 2l);
      (0x00000012, IFNZ 0x30);
      (0x00000018, PUSH 3l);
      (0x0000001E, IFNZ 0x30);
      (0x00000024, PUSH 0l);
      (0x0000002A, JUMP 0x36);
      (0x00000030, PUSH 1l);
      (0x00000036, ADD);
      (0x00000038, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 58; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (BinaryOp (ADD, (Number 1l),
                       (BinaryOp (PSEUDO_LOGOR, (Number 2l), (Number 3l)))))));
           addr = 6; end_addr = 58 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 1 ? 2 : 3;" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, IFZ 0x1e);
      (0x00000012, PUSH 2l);
      (0x00000018, JUMP 0x24);
      (0x0000001E, PUSH 3l);
      (0x00000024, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 38; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return (Some (TernaryOp ((Number 1l), (Number 2l), (Number 3l)))));
           addr = 6; end_addr = 38 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 1 ? 2 : 3 ? 4 : 5;" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, IFZ 0x1e);
      (0x00000012, PUSH 2l);
      (0x00000018, JUMP 0x3c);
      (0x0000001E, PUSH 3l);
      (0x00000024, IFZ 0x36);
      (0x0000002A, PUSH 4l);
      (0x00000030, JUMP 0x3c);
      (0x00000036, PUSH 5l);
      (0x0000003C, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 62; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (TernaryOp ((Number 1l), (Number 2l),
                       (TernaryOp ((Number 3l), (Number 4l), (Number 5l)))))));
           addr = 6; end_addr = 62 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return 1 + (2 ? 3 : 4 ? 5 : 6);" =
  decompile_test []
    [
      (0x00000006, PUSH 1l);
      (0x0000000C, PUSH 2l);
      (0x00000012, IFZ 0x24);
      (0x00000018, PUSH 3l);
      (0x0000001E, JUMP 0x42);
      (0x00000024, PUSH 4l);
      (0x0000002A, IFZ 0x3c);
      (0x00000030, PUSH 5l);
      (0x00000036, JUMP 0x42);
      (0x0000003C, PUSH 6l);
      (0x00000042, ADD);
      (0x00000044, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 70; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (BinaryOp (ADD, (Number 1l),
                       (TernaryOp ((Number 2l), (Number 3l),
                          (TernaryOp ((Number 4l), (Number 5l), (Number 6l)))))
                       ))));
           addr = 6; end_addr = 70 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return var1 ?? var2;" =
  decompile_test [ Ref String; Ref String ]
    [
      (0x00000006, SH_LOCALREF 0x0);
      (0x0000000C, DUP);
      (0x0000000E, PUSH (-1l));
      (0x00000014, EQUALE);
      (0x00000016, IFZ 0x24);
      (0x0000001C, POP);
      (0x0000001E, SH_LOCALREF 0x1);
      (0x00000024, DUP);
      (0x00000026, SP_INC);
      (0x00000028, RETURN);
    ];
  [%expect
    {|
    [{ addr = 6; end_addr = 42; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (TernaryOp (
                       (UnaryOp (NOT,
                          (BinaryOp (EQUALE,
                             (Load
                                (Var (LocalPage,
                                   { Ain.Variable.name = "var0"; save_name = "";
                                     type_ = (Type.Ref Type.String);
                                     init_val = None; group_index = 0 }
                                   ))),
                             (Number -1l)))
                          )),
                       (Load
                          (Var (LocalPage,
                             { Ain.Variable.name = "var0"; save_name = "";
                               type_ = (Type.Ref Type.String); init_val = None;
                               group_index = 0 }
                             ))),
                       (Load
                          (Var (LocalPage,
                             { Ain.Variable.name = "var1"; save_name = "";
                               type_ = (Type.Ref Type.String); init_val = None;
                               group_index = 0 }
                             )))
                       ))));
           addr = 6; end_addr = 42 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "var?.void_method();" =
  let func : Ain.Function.t array = [| make_function "void_method" |] in
  decompile_test ~func [ Ref (Struct 0) ]
    [
      (0x0000000E, SH_LOCALREF 0x0);
      (0x00000014, DUP);
      (0x00000016, PUSH (-1l));
      (0x0000001C, EQUALE);
      (0x0000001E, IFNZ 0x36);
      (0x00000024, CALLMETHOD 0);
      (0x0000002A, PUSH 0l);
      (0x00000030, JUMP 0x3e);
      (0x00000036, POP);
      (0x00000038, PUSH (-1l));
      (0x0000003E, POP);
      (0x00000040, RETURN);
    ];
  [%expect
    {|
    [{ addr = 14; end_addr = 66; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt = (Return None); addr = 42; end_addr = 66 };
          { txt =
            (Expression
               (Call (
                  (Method (
                     (Option
                        (Load
                           (Var (LocalPage,
                              { Ain.Variable.name = "var0"; save_name = "";
                                type_ = (Type.Ref (Type.Struct 0));
                                init_val = None; group_index = 0 }
                              )))),
                     { Ain.Function.id = 0; address = 0; name = "void_method";
                       kind = Ain.Function.Normal; capture = false;
                       return_type = Type.Void; vars = [||]; nr_args = 0;
                       crc = 0l }
                     )),
                  [])));
            addr = 14; end_addr = 42 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "return var?.int_method() ?? 42;" =
  let func : Ain.Function.t array =
    [| make_function "int_method" ~return_type:Type.Int |]
  in
  decompile_test ~func [ Ref (Struct 0) ]
    [
      (0x0000001C, SH_LOCALREF 0x0);
      (0x00000022, DUP);
      (0x00000024, PUSH (-1l));
      (0x0000002A, EQUALE);
      (0x0000002C, IFNZ 0x44);
      (0x00000032, CALLMETHOD 0);
      (0x00000038, PUSH 0l);
      (0x0000003E, JUMP 0x52);
      (0x00000044, POP);
      (0x00000046, PUSH (-1l));
      (0x0000004C, PUSH (-1l));
      (0x00000052, PUSH (-1l));
      (0x00000058, EQUALE);
      (0x0000005A, IFZ 0x68);
      (0x00000060, POP);
      (0x00000062, PUSH 42l);
      (0x00000068, RETURN);
    ];
  [%expect
    {|
    [{ addr = 28; end_addr = 106; labels = [];
       code =
       ({ txt = Seq; addr = -1; end_addr = -1 },
        [{ txt =
           (Return
              (Some (TernaryOp (
                       (UnaryOp (NOT,
                          (BinaryOp (EQUALE,
                             (Option
                                (Load
                                   (Var (LocalPage,
                                      { Ain.Variable.name = "var0";
                                        save_name = "";
                                        type_ = (Type.Ref (Type.Struct 0));
                                        init_val = None; group_index = 0 }
                                      )))),
                             (Number -1l)))
                          )),
                       (Call (
                          (Method (
                             (Load
                                (Var (LocalPage,
                                   { Ain.Variable.name = "var0"; save_name = "";
                                     type_ = (Type.Ref (Type.Struct 0));
                                     init_val = None; group_index = 0 }
                                   ))),
                             { Ain.Function.id = 0; address = 0;
                               name = "int_method"; kind = Ain.Function.Normal;
                               capture = false; return_type = Type.Int;
                               vars = [||]; nr_args = 0; crc = 0l }
                             )),
                          [])),
                       (Number 42l)))));
           addr = 28; end_addr = 106 }
          ]);
       is_jump_target = false }
      ]
    |}]

let%expect_test "declarations of struct variables in AIN v12" =
  let vers = Ain.ain.vers in
  Ain.ain.vers <- 12;
  let open Instructions in
  let localref n = [ PUSHLOCALPAGE; PUSH n ] in
  let create n =
    localref n @ [ DUP2; REF; DELETE; DUP2; NEW (0, -1); ASSIGN; POP ]
  in
  let copy_of n = localref n @ [ REF; A_REF; SR_ASSIGN ] in
  let insns =
    (* S var0; var0 = var3; *)
    create 0l @ [ POP; POP ] @ localref 0l @ [ REF ] @ copy_of 3l @ [ DELETE ]
    (* S var1 = var3; *)
    @ create 1l
    @ [ REF ] @ copy_of 3l @ [ DELETE ]
    (* The code of a declaration without the release of the old value *)
    @ localref 2l
    @ [ DUP2; NEW (0, -1); ASSIGN; POP; REF ]
    @ localref 3l
    @ [ REF; SR_ASSIGN; POP; RETURN ]
  in
  let code =
    List.mapi insns ~f:(fun i txt ->
        { Loc.txt; addr = i * 2; end_addr = (i * 2) + 2 })
  in
  let vars =
    Array.init 4 ~f:(fun i ->
        Ain.Variable.
          {
            name = Printf.sprintf "var%d" i;
            save_name = "";
            type_ = Type.Struct 0;
            init_val = None;
            group_index = 0;
          })
  in
  let f = make_function "testfunc" ~vars in
  let func : CodeSection.function_t =
    {
      func = f;
      name = "testfunc";
      owner = None;
      end_addr = List.length insns * 2;
      code;
      parent = None;
    }
  in
  let name : Ast.expr -> string = function
    | Load (Var (_, v)) -> v.name
    | Copy (Load (Var (_, v))) -> "copy of " ^ v.name
    | New _ -> "new"
    | _ -> "other"
  in
  BasicBlock.create ~setter_calls:(SetterCalls.create ()) func
  |> BasicBlock.generate_var_decls f
  |> List.iter ~f:(fun (bb : BasicBlock.t) ->
      List.iter
        (List.rev (snd bb.code))
        ~f:(fun (s : Ast.statement Loc.loc) ->
          match s.txt with
          | VarDecl (v, None) -> Stdio.printf "%s;\n" v.name
          | VarDecl (v, Some (_, e)) ->
              Stdio.printf "%s = %s;\n" v.name (name e)
          | Expression (AssignOp (_, Var (_, v), e)) ->
              Stdio.printf "%s <- %s\n" v.name (name e)
          | Return None -> Stdio.printf "return\n"
          | _ -> Stdio.printf "other\n"));
  Ain.ain.vers <- vers;
  [%expect
    {|
    var0;
    var0 <- copy of var3
    var1 = copy of var3;
    var2;
    var2 <- var3
    return
    |}]

let%expect_test "recover nested blocks in AIN v12" =
  let vers = Ain.ain.vers in
  Ain.ain.vers <- 12;
  let open Instructions in
  let localref n = [ PUSHLOCALPAGE; PUSH n ] in
  let create n =
    localref n @ [ DUP2; REF; DELETE; DUP2; NEW (0, -1); ASSIGN; POP; POP; POP ]
  in
  let delete n = localref n @ [ DUP2; REF; DELETE; PUSH (-1l); ASSIGN; POP ] in
  let insns =
    (* S var0; { S var1; { S var2; } } return; *)
    create 0l @ create 1l @ create 2l @ delete 2l @ delete 1l @ [ RETURN ]
  in
  let code =
    List.mapi insns ~f:(fun i txt ->
        { Loc.txt; addr = i * 2; end_addr = (i * 2) + 2 })
  in
  let vars =
    Array.init 3 ~f:(fun i ->
        Ain.Variable.
          {
            name = Printf.sprintf "var%d" i;
            save_name = "";
            type_ = Type.Struct 0;
            init_val = None;
            group_index = 0;
          })
  in
  let f = make_function "testfunc" ~vars in
  let func : CodeSection.function_t =
    {
      func = f;
      name = "testfunc";
      owner = None;
      end_addr = List.length insns * 2;
      code;
      parent = None;
    }
  in
  let body =
    BasicBlock.create ~setter_calls:(SetterCalls.create ()) func
    |> BasicBlock.generate_var_decls f
    |> ControlFlow.analyze
    |> Transform.apply_all_transforms func
  in
  let rec dump indent (s : Ast.statement Loc.loc) =
    match s.txt with
    | Block stmts ->
        Stdio.printf "%s{\n" indent;
        List.iter (List.rev stmts) ~f:(dump (indent ^ "  "));
        Stdio.printf "%s}\n" indent
    | VarDecl (v, None) -> Stdio.printf "%s%s;\n" indent v.name
    | Return None -> Stdio.printf "%sreturn;\n" indent
    | _ -> Stdio.printf "%sother;\n" indent
  in
  dump "" body;
  Ain.ain.vers <- vers;
  [%expect
    {|
    {
      var0;
      {
        var1;
        var2;
      }
    }
    |}]
