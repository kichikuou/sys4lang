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
open Loc
open Ast

let collect_lambdas lambdas parent body =
  let acc = ref [] in
  Ast.walk body ~expr_cb:(function
    | BoundMethod (_, ({ kind = Lambda; _ } as f)) ->
        let f = Hashtbl.find_exn lambdas f.id in
        f.CodeSection.parent <- Some parent;
        acc := f :: !acc
    | _ -> ());
  List.rev !acc

(* HACK: In the Darknesshero Rance mod, damageall/quakeall/healall use an
   array<tagBattleBusho> as an array of nullable references.  For example, the
   essential bytecode sequence

     batnums; i; REF; DELETE; PUSH -1; ASSIGN

   releases the object referenced by batnums[i] and stores NULL in that array
   slot.  The VM supports this, but JAF/sys4c cannot express reference
   assignment to a struct-array element directly.  Rewrite the temporary to the
   representation used by the original Rance7.ain instead.  In source-like
   notation, the transformation is:

     // DHR semantics; the assignment itself is not valid JAF.
     array@tagBattleBusho batnums[6]; batnums[i] <- value;
       =>
     // Valid JAF accepted by sys4c.
     array@RefTagBattleBusho batnums[6]; batnums[i].value <- value;

   RefTagBattleBusho contains a single `ref tagBattleBusho value` member, so
   this preserves the references held by the array while producing valid JAF. *)
let rewrite_dhr_battle_busho_array (f : CodeSection.function_t) stmt =
  let affected_function =
    List.mem
      [ "tagBattle@damageall"; "tagBattle@quakeall"; "tagBattle@healall" ]
      f.func.name ~equal:String.equal
  in
  if not affected_function then stmt
  else
    match
      ( Hashtbl.find Ain.ain.struct_by_name "tagBattleBusho",
        Hashtbl.find Ain.ain.struct_by_name "RefTagBattleBusho" )
    with
    | Some busho, Some wrapper -> (
        match
          ( Array.find_mapi f.func.vars ~f:(fun i v ->
                match v with
                | { name = "batnums"; type_ = Type.Array (Type.Struct sno); _ }
                  when sno = busho.id ->
                    Some (i, v)
                | _ -> None),
            Array.find_mapi wrapper.members ~f:(fun i v ->
                match v with
                | { name = "value"; type_ = Type.Ref (Type.Struct sno); _ }
                  when sno = busho.id ->
                    Some (i, v)
                | _ -> None) )
        with
        | Some (var_index, old_var), Some (value_index, _) ->
            let new_var =
              { old_var with type_ = Type.Array (Type.Struct wrapper.id) }
            in
            let is_old_var v = phys_equal v old_var || Poly.equal v old_var in
            let is_new_array = function
              | Load (Var (LocalPage, v)) -> phys_equal v new_var
              | _ -> false
            in
            let member_slot array index =
              Slot
                ( Load (Slot (array, index)),
                  Number (Int32.of_int_exn value_index) )
            in
            let rewrite_expr = function
              | Load (Var (LocalPage, v)) when is_old_var v ->
                  Load (Var (LocalPage, new_var))
              | RefTo (Var (LocalPage, v)) when is_old_var v ->
                  RefTo (Var (LocalPage, new_var))
              | Call (Builtin (op, Var (LocalPage, v)), args) when is_old_var v
                ->
                  Call (Builtin (op, Var (LocalPage, new_var)), args)
              | Load (Slot (array, index)) when is_new_array array ->
                  Load (member_slot array index)
              | RefTo (Slot (array, index)) when is_new_array array ->
                  RefTo (member_slot array index)
              | AssignOp (op, Slot (array, index), rhs) when is_new_array array
                ->
                  AssignOp (op, member_slot array index, rhs)
              | expr -> expr
            in
            let stmt = Ast.map_expr stmt ~f:rewrite_expr in
            let stmt =
              Ast.map_stmt stmt ~f:(function
                | VarDecl (v, init) when is_old_var v -> VarDecl (new_var, init)
                | stmt -> stmt)
            in
            f.func.vars.(var_index) <- new_var;
            Stdio.eprintf
              "Warning: Rewriting %s's array<tagBattleBusho> temporary as "
              f.func.name;
            Stdio.eprintf "array<RefTagBattleBusho>\n";
            stmt
        | _ -> stmt)
    | _ -> stmt

let rec decompile_function ~hll_types ~setter_calls ~lambdas
    (f : CodeSection.function_t) =
  let struc = match f.owner with Some (Struct s) -> Some s | _ -> None in
  let body =
    BasicBlock.create ~setter_calls f
    |> BasicBlock.generate_var_decls f.func
    |> ControlFlow.analyze
    |> BasicBlock.prepend_var_decls f.func
    |> rewrite_dhr_battle_busho_array f
    |> (new TypeAnalysis.analyzer hll_types f.func struc)#analyze_statement
    |> Transform.apply_all_transforms f
  in
  let lambdas =
    collect_lambdas lambdas f body
    |> List.map ~f:(decompile_function ~hll_types ~setter_calls ~lambdas)
  in
  Decompiled.{ func = f.func; struc; name = f.name; body; lambdas }

let rec inspect_function (f : CodeSection.function_t) ~lambdas ~print_addr =
  let struc = match f.owner with Some (Struct s) -> Some s | _ -> None in
  BasicBlock.create ~setter_calls:(SetterCalls.create ()) f
  |> (fun bbs ->
  Stdio.printf "BasicBlock representation:\n%s\n\n"
    ([%show: BasicBlock.t list] bbs);
  bbs)
  |> BasicBlock.generate_var_decls f.func
  |> ControlFlow.analyze
  |> BasicBlock.prepend_var_decls f.func
  |> rewrite_dhr_battle_busho_array f
  |> (fun stmt ->
  Stdio.printf "\nAST representation:\n%s\n" ([%show: Ast.statement loc] stmt);
  stmt)
  |> (new TypeAnalysis.analyzer (HllTypes.create ()) f.func struc)
       #analyze_statement
  |> Transform.apply_all_transforms f
  |> fun body ->
  let printer = new CodeGen.code_printer ~print_addr "" in
  let lambdas =
    collect_lambdas lambdas f body
    |> List.map ~f:(inspect_function ~lambdas ~print_addr)
  in
  let func =
    Decompiled.{ func = f.func; struc; name = f.name; body; lambdas }
  in
  printer#print_function func;
  Stdio.printf "\nDecompiled code:\n%s\n" (Buffer.contents printer#get_buffer);
  func

let to_variable_list vars =
  List.map (Array.to_list vars) ~f:Decompiled.from_ain_variable

type analyzed_initializer_function = {
  is_empty : bool;
  vtable : int array option;
  vars : Decompiled.variable list;
}

let analyze_initializer_function stmt vars =
  let stmts =
    match stmt with
    | { txt = Ast.Block stmts; _ } -> List.rev stmts
    | _ -> [ stmt ]
  in
  let h_dims = Stdlib.Hashtbl.create (Array.length vars) in
  let h_initvals = Stdlib.Hashtbl.create (Array.length vars) in
  let vtable = ref [||] in
  List.iter stmts ~f:(function
    | {
        txt =
          Expression (Call (Builtin (Instructions.A_ALLOC, Var (_, v)), dims));
        _;
      } ->
        Stdlib.Hashtbl.add h_dims v dims
    | {
        txt =
          Expression
            (Call
               ( HllFunc ("Array", { name = "Alloc"; _ }),
                 Load (Var (_, v)) :: dims ));
        _;
      } -> (
        let dims =
          List.take_while dims ~f:(function Number -1l -> false | _ -> true)
        in
        match (v.name, dims) with
        | "<vtable>", [ Number len ] ->
            vtable := Array.create ~len:(Int32.to_int_exn len) (-1)
        | _ -> Stdlib.Hashtbl.add h_dims v dims)
    | {
        txt =
          Expression
            (AssignOp
               (ASSIGN, Elem (Load (Var (StructPage, v)), Number i), Number m));
        _;
      }
      when String.equal v.name "<vtable>" ->
        !vtable.(Int32.to_int_exn i) <- Int32.to_int_exn m
    | {
        txt = Expression (AssignOp (_, Var ((StructPage | GlobalPage), v), e));
        _;
      }
      when Ain.ain.vers >= 12 ->
        Stdlib.Hashtbl.add h_initvals v e
    | stmt ->
        Printf.failwithf "unexpected statement in initializer function: %s"
          (Ast.show_statement stmt.txt)
          ());
  {
    is_empty = List.is_empty stmts;
    vars =
      List.map (Array.to_list vars) ~f:(fun v ->
          let var = Decompiled.from_ain_variable v in
          {
            var with
            dims =
              (match Stdlib.Hashtbl.find_opt h_dims v with
              | None -> var.dims
              | Some dims -> dims);
            initval =
              Option.first_some
                (Stdlib.Hashtbl.find_opt h_initvals v)
                var.initval;
          });
    vtable = (if Array.is_empty !vtable then None else Some !vtable);
  }

let extract_enum_values = function
  | Ast.Return (Some e) ->
      let rec extract = function
        | Ast.TernaryOp (BinaryOp (EQUALE, _, EnumValue (_, n)), String s, rest)
          ->
            (s, n) :: extract rest
        | String "" -> []
        | _ -> failwith "unexpected expression in enum stringifier"
      in
      extract e
  | _ -> failwith "unexpected statement in enum stringifier"

type decompiled_ain = {
  structs : Decompiled.struct_t array;
  globals : Decompiled.variable list;
  global_lambdas : Decompiled.function_t list;
  enums : Decompiled.enum_t array;
  hll_types : HllTypes.t;
  setter_calls : SetterCalls.t;
  srcs : (string * Decompiled.function_t list) list;
  ain_minor_version : int;
}

(* Ain 6 minor versions:
   - 6.0: Alice 2010, Shaman's Sanctuary, Daiteikoku, Rance Quest
   - 6.10 (DELG introduced): Oyako Rankan, Pastel Chime 3, Drapeko, Rance 01
   - 6.20 (MSG1 introduced): Rance 9, Blade Briders
   - 6.30 (SH_LOCALREF and other instructions removed): Evenicle, Rance 03 *)
let determine_ain_minor_version code =
  let has_sh_localref code =
    List.exists code ~f:(function
      | { txt = Instructions.SH_LOCALREF _; _ } -> true
      | _ -> false)
  in
  if Ain.ain.vers <> 6 then 0
  else if Array.is_empty Ain.ain.delg then 0
  else if Option.is_none Ain.ain.msg1_uk then 10
  else if has_sh_localref code then 20
  else 30

let is_rance7_bad_function (f : Decompiled.function_t) =
  match f with
  | {
      struc = Some {name = "tagBusho"; _};
      name = "getSp";
      body = { txt = (Block [{txt = Return (Some (Load (Var (StructPage, {name = "m_sName"; _ })))); _ }]); _ }; _
    } -> true
  | _ -> false
[@@ocamlformat "disable"]

(* In Rance10, lambdas in the static methods of SkillEffectProcessLeaderState
   call the method IsExistExceptSkill of this. A static method has no this, so
   the source cannot have these calls. The method does not use this. Its body
   moves to a new static method, which the method and the lambdas call. *)
let fix_rance10_lambdas_in_static_methods (structs : Decompiled.struct_t array)
    srcs =
  let method_name = "SkillEffectProcessLeaderState@IsExistExceptSkill"
  and static_name =
    "SkillEffectProcessLeaderState::IsExistExceptSkill_static"
  in
  let find name =
    List.find_map srcs ~f:(fun (_, funcs) ->
        List.find funcs ~f:(fun (f : Decompiled.function_t) ->
            String.equal f.func.name name))
  in
  match (find method_name, find static_name) with
  | Some ({ struc = Some struc; _ } as original), None ->
      Stdio.eprintf "Warning: Moving the body of %s to %s\n" method_name
        static_name;
      let static_func = { original.func with id = -1; name = static_name } in
      let static_method =
        { original with func = static_func; struc = None; name = static_name }
      in
      let forwarding_call =
        Ast.Call
          ( Function static_func,
            List.map (Ain.Function.args original.func) ~f:(fun v ->
                Ast.Load (Var (LocalPage, v))) )
      in
      let forwarder =
        {
          original with
          body =
            {
              original.body with
              txt =
                Block
                  [ { original.body with txt = Return (Some forwarding_call) } ];
            };
          lambdas = [];
        }
      in
      let rec call_static (lambda : Decompiled.function_t) =
        {
          lambda with
          body =
            Ast.map_expr lambda.body ~f:(function
              | Call (Method (Page StructPage, m), args)
                when m.id = original.func.id ->
                  Call (Function static_func, args)
              | e -> e);
          lambdas = List.map lambda.lambdas ~f:call_static;
        }
      in
      let fix (f : Decompiled.function_t) =
        if phys_equal f original then [ forwarder; static_method ]
        else if Option.is_some (ClassDecl.static_method f.func) then
          [ { f with lambdas = List.map f.lambdas ~f:call_static } ]
        else [ f ]
      in
      let s = structs.(struc.id) in
      s.methods <-
        List.concat_map s.methods ~f:(fun f ->
            if phys_equal f original then [ f; static_method ] else [ f ]);
      List.map srcs ~f:(fun (fname, funcs) ->
          (fname, List.concat_map funcs ~f:fix))
  | _ -> srcs

let process_generated_constructors ~hll_types ~setter_calls
    (structs : Decompiled.struct_t array) (parsed : CodeSection.t) =
  {
    parsed with
    files =
      List.map parsed.files ~f:(fun (fname, funcs) ->
          let funcs =
            List.filter funcs ~f:(fun func ->
                match func with
                | {
                 CodeSection.owner = Some (Struct struc);
                 name = "0" | "2";
                 _;
                } -> (
                    try
                      let f =
                        decompile_function ~hll_types ~setter_calls
                          ~lambdas:parsed.lambdas func
                      in
                      let inits =
                        analyze_initializer_function f.body struc.members
                      in
                      if String.equal f.name "2" || not inits.is_empty then (
                        let s = structs.(struc.id) in
                        s.members <- inits.vars;
                        Option.iter inits.vtable ~f:(fun vt ->
                            Ain.ain.strt.(struc.id).vtable <- vt);
                        s.initval_lambdas <- f.lambdas;
                        false)
                      else true
                    with _ -> true)
                | _ -> true)
          in
          (fname, funcs));
  }

(* Ain v1 scenario labels (SLBL section) are not recorded in the FUNC table.
   Each label points to bare code that is a single `CALLFUNC <func>` (no args),
   and the decompiler drops that bare code as junk. Here we synthesize a
   `#name() { Func(); }` label function directly from the SLBL entry and the one
   instruction it points to, then place it right before the called function in
   the same source file. *)
let synthesize_scenario_labels code srcs =
  if Array.is_empty Ain.ain.slbl then srcs
  else begin
    let addr_to_insn = Hashtbl.create (module Int) in
    List.iter code ~f:(fun (insn : Instructions.instruction loc) ->
        Hashtbl.set addr_to_insn ~key:insn.addr ~data:insn.txt);
    let labels_by_func = Hashtbl.create (module Int) in
    Array.iter Ain.ain.slbl ~f:(fun (sl : Ain.ScenarioLabel.t) ->
        let addr = Int32.to_int_exn sl.address in
        let func_id =
          match Hashtbl.find addr_to_insn addr with
          | Some (Instructions.CALLFUNC n) -> n
          | _ ->
              Printf.failwithf
                "scenario label \"%s\" at 0x%x is not a single CALLFUNC" sl.name
                addr ()
        in
        let called = Ain.ain.func.(func_id) in
        if called.nr_args <> 0 then
          Printf.failwithf
            "scenario label \"%s\" calls %s, which takes arguments" sl.name
            called.name ();
        let label_func : Ain.Function.t =
          {
            id = -1;
            address = addr;
            name = sl.name;
            kind = Label;
            capture = false;
            return_type = Void;
            vars = [||];
            nr_args = 0;
            crc = 0l;
          }
        in
        let call =
          {
            txt = Ast.Expression (Call (Function called, []));
            addr;
            end_addr = addr;
          }
        in
        let body = { txt = Ast.Block [ call ]; addr; end_addr = addr } in
        let f =
          Decompiled.
            {
              func = label_func;
              struc = None;
              name = sl.name;
              body;
              lambdas = [];
            }
        in
        Hashtbl.add_multi labels_by_func ~key:func_id ~data:f);
    let srcs =
      List.map srcs ~f:(fun (fname, funcs) ->
          let funcs =
            List.concat_map funcs ~f:(fun (func : Decompiled.function_t) ->
                match Hashtbl.find labels_by_func func.func.id with
                | Some labels ->
                    Hashtbl.remove labels_by_func func.func.id;
                    labels @ [ func ]
                | None -> [ func ])
          in
          (fname, funcs))
    in
    Hashtbl.iter_keys labels_by_func ~f:(fun func_id ->
        Stdio.eprintf
          "Warning: scenario label target function %s not found in output\n"
          Ain.ain.func.(func_id).name);
    srcs
  end

let decompile ~move_to_original_file ~continue_on_error =
  let code = Instructions.decode Ain.ain.code in
  let code = CodeSection.preprocess_ain_v0 code in
  Ain.ain.ifthen_optimized <- Instructions.detect_ifthen_optimization code;
  let structs =
    Array.map Ain.ain.strt ~f:(fun struc ->
        Decompiled.
          {
            struc;
            members = to_variable_list struc.members;
            methods = [];
            initval_lambdas = [];
          })
  in
  let global_lambdas = ref [] in
  let hll_types = HllTypes.create () in
  let setter_calls = SetterCalls.create () in
  let CodeSection.{ files; lambdas } =
    let open CodeSection in
    CodeSection.parse code
    |> remove_overridden_functions ~move_to_original_file
    |> remove_readonly_versions |> fix_or_remove_known_broken_functions
    (* For vtable analysis, generated constructors need to be processed first. *)
    |> process_generated_constructors ~hll_types ~setter_calls structs
  in
  let enums =
    Array.map Ain.ain.enum ~f:(fun name -> Decompiled.{ name; values = [] })
  in
  let globals = ref (to_variable_list Ain.ain.glob) in
  let srcs =
    List.map files ~f:(fun (fname, funcs) ->
        let decompiled_funcs = ref [] in
        let process_func func =
          try
            let f = decompile_function ~hll_types ~setter_calls ~lambdas func in
            match func with
            | { owner = Some (Enum id); name = "String"; _ } ->
                enums.(id).values <- extract_enum_values f.body.txt
            | { owner = Some (Enum _); _ } -> () (* ignore *)
            | { owner = Some (Struct struc); _ } ->
                let s = structs.(struc.id) in
                let f =
                  if String.equal f.name "0" then
                    {
                      f with
                      body = Transform.remove_generated_initializer_call f.body;
                    }
                  else f
                in
                if is_rance7_bad_function f then
                  Stdio.eprintf
                    "Warning: Removing ill-typed tagBusho::getSp() function\n"
                else (
                  if not (phys_equal f.func.kind Lambda) then
                    s.methods <- f :: s.methods;
                  (* The class declaration has the bodies of accessors and
                     hooks. *)
                  if not (ClassDecl.in_class_decl f) then
                    decompiled_funcs := f :: !decompiled_funcs)
            | { owner = None; name = "0"; _ } ->
                globals :=
                  (analyze_initializer_function f.body Ain.ain.glob).vars;
                global_lambdas := f.lambdas
            | { owner = None; name = "NULL"; _ } -> ()
            | _ ->
                Option.iter (ClassDecl.static_method f.func)
                  ~f:(fun (struc, _) ->
                    let s = structs.(struc.id) in
                    s.methods <- f :: s.methods);
                decompiled_funcs := f :: !decompiled_funcs
          with e ->
            Stdio.eprintf "Error while decompiling function %s\n" func.func.name;
            if continue_on_error then Stdio.eprintf "%s\n" (Exn.to_string e)
            else raise e
        in
        List.iter funcs ~f:process_func;
        (fname, List.rev !decompiled_funcs))
  in
  let srcs = synthesize_scenario_labels code srcs in
  Array.iter structs ~f:(fun s -> s.methods <- List.rev s.methods);
  let srcs = fix_rance10_lambdas_in_static_methods structs srcs in
  let ain_minor_version = determine_ain_minor_version code in
  {
    srcs;
    structs;
    globals = !globals;
    global_lambdas = !global_lambdas;
    enums;
    hll_types;
    setter_calls;
    ain_minor_version;
  }

let inspect funcname ~print_addr =
  let code = Instructions.decode Ain.ain.code in
  let code = CodeSection.preprocess_ain_v0 code in
  Ain.ain.ifthen_optimized <- Instructions.detect_ifthen_optimization code;
  let structs =
    Array.map Ain.ain.strt ~f:(fun struc ->
        Decompiled.
          {
            struc;
            members = to_variable_list struc.members;
            methods = [];
            initval_lambdas = [];
          })
  in
  let CodeSection.{ files; lambdas } =
    CodeSection.parse code
    |> CodeSection.remove_overridden_functions ~move_to_original_file:false
    |> process_generated_constructors ~hll_types:(HllTypes.create ())
         ~setter_calls:(SetterCalls.create ()) structs
  in
  let has_name (f : CodeSection.function_t) =
    String.equal f.func.name funcname
  in
  match
    Option.first_some
      (List.find_map files ~f:(fun (_, funcs) -> List.find funcs ~f:has_name))
      (List.find (Hashtbl.data lambdas) ~f:has_name)
  with
  | None -> failwith ("cannot find function " ^ funcname)
  | Some f -> inspect_function f ~lambdas ~print_addr |> ignore

let export ~print_addr decompiled ain_path write_to_file =
  let sources = ref [] in
  let dbginfo = CodeGen.create_debug_info () in
  let generate ?(add_to_inc = true) fname f =
    if add_to_inc then sources := fname :: !sources;
    let fname_components = String.split fname ~on:'\\' in
    let unix_fname = String.concat ~sep:"/" fname_components in
    let pr =
      new CodeGen.code_printer
        ~print_addr ~dbginfo ~enums:decompiled.enums unix_fname
    in
    f pr;
    write_to_file unix_fname pr#get_buffer
  in
  generate "constants.jaf" (fun pr -> pr#print_constants);
  generate "classes.jaf" (fun pr ->
      pr#print_templates
        (Array.to_list decompiled.structs)
        ~instance:(fun (struc : Decompiled.struct_t) ->
          Template.instance_of struc.struc.name ~nr_params:0)
        ~print:(fun struc ->
          if List.is_empty struc.struc.implementers then
            pr#print_class_decl
              (ClassDecl.restore decompiled.setter_calls struc)
          else
            pr#print_interface_decl
              (ClassDecl.Interface.restore decompiled.setter_calls struc);
          pr#print_newline);
      Array.iter decompiled.enums ~f:(fun enum ->
          pr#print_enum_decl enum;
          pr#print_newline);
      Array.iter Ain.ain.fnct ~f:(fun ft ->
          pr#print_functype_decl "functype" ft);
      (* The source does not declare the instances of DG_Func. *)
      let is_dg_func (ft : Ain.FuncType.t) =
        Ain.ain.vers >= 12 && String.is_prefix ft.name ~prefix:"DG_Func<"
      in
      pr#print_templates
        (List.filter (Array.to_list Ain.ain.delg) ~f:(Fn.non is_dg_func))
        ~instance:(fun (ft : Ain.FuncType.t) ->
          Template.instance_of ft.name
            ~nr_params:(CodeGen.nr_params (Ain.FuncType.args ft)))
        ~print:(pr#print_functype_decl "delegate"));
  generate "globals.jaf" (fun pr ->
      pr#print_globals decompiled.globals decompiled.global_lambdas);
  Array.iter Ain.ain.hll0 ~f:(fun hll ->
      generate ~add_to_inc:false
        ("HLL/" ^ hll.name ^ ".hll")
        (fun pr -> pr#print_hll decompiled.hll_types hll));
  generate "HLL\\hll.inc" (fun pr -> pr#print_hll_inc);
  (* The instances of a function template are printed in the file of the
     first instance. *)
  let instance (f : Decompiled.function_t) =
    Template.instance_of f.func.name
      ~nr_params:(CodeGen.nr_params (Ain.Function.args f.func))
  in
  let instances = Hashtbl.Poly.create () in
  List.iter decompiled.srcs ~f:(fun (_, funcs) ->
      List.iter funcs ~f:(fun f ->
          Option.iter (instance f) ~f:(fun i ->
              Hashtbl.add_multi instances ~key:i.template ~data:f)));
  Hashtbl.map_inplace instances ~f:List.rev;
  let instances_of (f : Decompiled.function_t) =
    match instance f with
    | None -> [ f ]
    | Some i -> (
        match Hashtbl.find_exn instances i.template with
        | first :: _ as all when phys_equal first f -> all
        | _ -> [])
  in
  let file_groups =
    List.filter_map decompiled.srcs ~f:(fun (fname, funcs) ->
        let groups =
          List.map funcs ~f:instances_of
          |> List.filter ~f:(Fn.non List.is_empty)
        in
        if List.is_empty groups then None else Some (fname, groups))
  in
  let file_groups =
    if Array.is_empty Ain.ain.fnam then
      FileName.assign_names
        ~reserved:[ "constants.jaf"; "classes.jaf"; "globals.jaf" ]
        ~funcs:(List.map ~f:List.hd_exn) file_groups
    else file_groups
  in
  List.iter file_groups ~f:(fun (fname, groups) ->
      generate fname (fun pr ->
          List.iter groups
            ~f:
              (pr#print_templates ~instance ~print:(fun func ->
                   pr#print_function func;
                   pr#print_newline))));
  generate ~add_to_inc:false "main.inc" (fun pr ->
      pr#print_inc (List.rev !sources));
  let project : CodeGen.project_t =
    {
      name = Stdlib.Filename.(remove_extension @@ basename ain_path);
      output_dir = Stdlib.Filename.dirname ain_path;
      ain_minor_version = decompiled.ain_minor_version;
    }
  in
  generate ~add_to_inc:false (project.name ^ ".pje") (fun pr ->
      pr#print_pje project);
  generate ~add_to_inc:false "debug_info.json" (fun pr -> pr#print_debug_info)
