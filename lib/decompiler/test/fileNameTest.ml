open Base
open Decompiler

let%expect_test "choose_from_free_names" =
  let test names =
    let res =
      Option.value (FileName.choose_from_free_names names) ~default:"<none>"
    in
    Stdio.printf "%s\n" res
  in
  test [ "AFL_GetTime" ];
  test [ "AFL_Parts_Add"; "AFL_Parts_Set"; "AFL_Parts_Clear" ];
  test [ "AFL_Parts"; "AFL_Parts_Set" ];
  test [ "AFL_PlayTime_Get"; "AFL_Player_Set" ];
  test [ "t２５５／スタート"; "t２５５／説明"; "t２５５／戦闘前" ];
  test [ "Ａ＿回想登録"; "Ａ＿回想確認" ];
  test [ "getElementColor"; "getOrganizationColor" ];
  test [ "_foo_bar"; "_foo_baz" ];
  test [ "a_1"; "a_2" ];
  [%expect
    {|
    AFL_GetTime
    AFL_Parts
    AFL_Parts
    AFL
    t２５５
    <none>
    <none>
    _foo
    <none>
    |}]

let%expect_test "sanitize_component" =
  let test s =
    Stdio.printf "%s\n" (FileName.sanitize_component ~fallback:"42" s)
  in
  test "normal_name";
  test "a/b\\c:d*e?f\"g<h>i|j";
  test "  trimmed...  ";
  test "...";
  test "..";
  test "";
  test (String.make 80 'x');
  [%expect
    {|
    normal_name
    a_b_c_d_e_f_g_h_i_j
    trimmed
    42
    42
    42
    xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx
    |}]

let%expect_test "infer_path_from_owners" =
  let open FileName in
  let test owners =
    let dirs, base = infer_path_from_owners owners in
    let base = Option.value base ~default:"<fallback>" in
    Stdio.printf "%s\n" (String.concat ~sep:"\\" (dirs @ [ base ]))
  in
  (* Single class *)
  test [ Class "CASColor"; Class "CASColor" ];
  (* Namespaced class *)
  test [ Class "activity::detail::CActivity" ];
  (* Multiple classes: most methods wins *)
  test [ Class "HelperInfo"; Class "MainClass"; Class "MainClass" ];
  (* Multiple classes: tie goes to first appearance *)
  test [ Class "FirstClass"; Class "SecondClass" ];
  (* Class takes priority over free functions *)
  test [ Free "CF_CASColor"; Class "CASColor" ];
  (* Namespaced free functions with LCP *)
  test
    [
      Namespace ("time::detail", "PlayTime_Update");
      Namespace ("time::detail", "PlayTime_Reset");
    ];
  (* Namespaced free functions without LCP: fallback to namespace leaf *)
  test [ Namespace ("activity", "End"); Namespace ("activity", "GetParts") ];
  test
    [
      Namespace ("activity::detail", "RunSingle");
      Namespace ("activity::detail", "Create");
    ];
  (* Top-level free functions with and without LCP *)
  test [ Free "AFL_Parts_Add"; Free "AFL_Parts_Set" ];
  test [ Free "Foo"; Free "Bar" ];
  [%expect
    {|
    CASColor
    activity\detail\CActivity
    MainClass
    FirstClass
    CASColor
    time\detail\PlayTime
    activity\activity
    activity\detail\detail
    AFL_Parts
    Foo
    |}]

let%expect_test "assign_names collision and reserved" =
  let make_func ?struc name : Decompiled.function_t =
    let func : Ain.Function.t =
      {
        id = 0;
        address = 0;
        name;
        kind = Normal;
        capture = false;
        return_type = Void;
        vars = [||];
        nr_args = 0;
        crc = 0l;
      }
    in
    let body = Loc.{ txt = Ast.Block []; addr = 0; end_addr = 0 } in
    { func; struc; name; body; lambdas = [] }
  in
  let make_struct name : Ain.Struct.t =
    {
      id = 0;
      name;
      interfaces = [||];
      implementers = [];
      constructor = -1;
      destructor = -1;
      members = [||];
      vtable = [||];
    }
  in
  let s_foo = make_struct "Foo" in
  let s_foo_lower = make_struct "foo" in
  let s_ns = make_struct "ns::Bar" in
  let files =
    [
      ("1.jaf", [ make_func "classes" ]);
      ("2.jaf", [ make_func ~struc:s_foo "Foo@a" ]);
      ("3.jaf", [ make_func ~struc:s_foo_lower "foo@b" ]);
      ("4.jaf", [ make_func ~struc:s_ns "ns::Bar@c" ]);
      ("5.jaf", [ make_func ~struc:s_ns "ns::Bar@d" ]);
    ]
  in
  let assigned =
    FileName.assign_names
      ~reserved:[ "constants.jaf"; "classes.jaf"; "globals.jaf" ]
      ~funcs:Fn.id files
  in
  List.iter assigned ~f:(fun (name, _) -> Stdio.printf "%s\n" name);
  [%expect
    {|
    classes_2.jaf
    Foo.jaf
    foo_2.jaf
    ns\Bar.jaf
    ns\Bar_2.jaf
    |}]
