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
open Common.Util
open Loc
open Instructions

type function_owner = Struct of Ain.Struct.t | Enum of int

type function_t = {
  func : Ain.Function.t;
  name : string; (* without struct name *)
  owner : function_owner option;
  end_addr : int;
  code : instruction loc list;
  mutable parent : function_t option;
}

type t = {
  files : (string * function_t list) list;
  lambdas : (int, function_t) Hashtbl.t;
}

let func_addr f =
  match List.hd f.code with Some insn -> insn.addr | None -> f.end_addr

(* In Ain v0, when a Function.t is a method, its name field contains the class
   name (the method name is not recorded anywhere). To simplify the
   decompilation process, rename them to align with the Ain v1+ naming
   convention. *)
let rename_ain_v0_methods () =
  if Ain.ain.vers = 0 then
    Array.iteri Ain.ain.func ~f:(fun i func ->
        match
          Array.find Ain.ain.strt ~f:(fun s -> String.equal s.name func.name)
        with
        | Some s when s.constructor = i ->
            func.name <- Printf.sprintf "%s@0" func.name
        | Some s when s.destructor = i ->
            func.name <- Printf.sprintf "%s@1" func.name
        | Some _ -> func.name <- Printf.sprintf "%s@method%d" func.name i
        | None -> ())

(* Ain v0 doesn't have FUNC/EOF instructions, so insert them *)
let rec insert_func acc next_fno = function
  | ({ addr; _ } as hd) :: tl
    when next_fno < Array.length Ain.ain.func
         && addr = Ain.ain.func.(next_fno).address ->
      insert_func
        (hd :: { addr; end_addr = addr; txt = FUNC next_fno } :: acc)
        (next_fno + 1) tl
  | hd :: tl -> insert_func (hd :: acc) next_fno tl
  | [] -> List.rev ({ addr = -1; end_addr = -1; txt = EOF 0 } :: acc)

let preprocess_ain_v0 code =
  if Ain.ain.vers = 0 then (
    rename_ain_v0_methods ();
    Ain.ain.fnam <- [| "all.jaf" |];
    insert_func [] 0 code)
  else code

let group_by_source_file code =
  let rec aux acc curr = function
    | [] ->
        if List.is_empty curr then List.rev acc
        else
          (* ain file patched by AinDecompiler *)
          let eof = { addr = -1; end_addr = -1; txt = EOF (-1) } in
          aux (("remaining.jaf", List.rev (eof :: curr)) :: acc) [] []
    | ({ txt = EOF n; _ } as hd) :: tl ->
        let fname =
          if Array.is_empty Ain.ain.fnam then Printf.sprintf "%d.jaf" n
          else Ain.ain.fnam.(n)
        in
        aux ((fname, List.rev (hd :: curr)) :: acc) [] tl
    | hd :: tl -> aux acc (hd :: curr) tl
  in
  aux [] [] code

let parse_method_name s =
  match String.lsplit2 s ~on:'@' with
  | None -> (
      match parse_qualified_name s with
      | None, _ -> (None, s)
      | Some qualifier, name -> (
          match Hashtbl.find Ain.ain.enum_by_name qualifier with
          | Some enum -> (Some (Enum enum), name)
          | None -> (None, s)))
  | Some (left, name) -> (
      match Hashtbl.find Ain.ain.struct_by_name left with
      | Some struc -> (Some (Struct struc), name)
      | None -> (
          match Hashtbl.find Ain.ain.enum_by_name left with
          | Some enum -> (Some (Enum enum), name)
          | None -> (None, name)))

let rec parse_function func_id code lambdas =
  let rec aux acc = function
    | { addr = end_addr; txt = ENDFUNC n; _ } :: tl ->
        if n <> func_id then
          Printf.failwithf "Unexpected ENDFUNC %d at 0x%x (ENDFUNC %d expected)"
            n end_addr func_id ()
        else
          let func = Ain.ain.func.(func_id) in
          let owner, name = parse_method_name func.name in
          ( { func; name; owner; end_addr; code = List.rev acc; parent = None },
            tl )
    | { txt = FUNC n; _ } :: tl when phys_equal Ain.ain.func.(n).kind Lambda
      -> (
        let lambda, code = parse_function n tl lambdas in
        Hashtbl.add_exn lambdas ~key:n ~data:lambda;
        (* Remove JUMP over the lambda *)
        match (acc, code) with
        | ( { addr = addr1; txt = JUMP addr2; _ } :: acc_tl,
            { addr = addr2'; end_addr; txt = insn } :: code_tl )
          when addr2 = addr2' ->
            aux acc_tl ({ addr = addr1; end_addr; txt = insn } :: code_tl)
        | _, _ -> Printf.failwithf "No JUMP that skips %s" lambda.func.name ())
    | { addr = end_addr; txt = FUNC _ | EOF _; _ } :: _ as code ->
        (* constructors are missing ENDFUNCs. *)
        let func = Ain.ain.func.(func_id) in
        let owner, name = parse_method_name func.name in
        ( { func; name; owner; end_addr; code = List.rev acc; parent = None },
          code )
    | hd :: tl -> aux (hd :: acc) tl
    | [] -> failwith "unexpected end of code section"
  in
  aux [] code

let parse_functions code lambdas =
  let rec aux acc = function
    | { txt = FUNC func_id; _ } :: tl ->
        let parsed, code = parse_function func_id tl lambdas in
        if phys_equal parsed.func.kind Lambda then (
          Hashtbl.add_exn lambdas ~key:func_id ~data:parsed;
          aux acc code)
        else aux (parsed :: acc) code
    | [ { txt = EOF _; _ } ] -> List.rev acc
    | _ :: tl -> aux acc tl (* Junk code after EOF, ignore *)
    | [] -> failwith "unexpected end of code section"
  in
  aux [] code

let parse code =
  let lambdas = Hashtbl.create (module Int) in
  let files =
    group_by_source_file code
    |> List.map ~f:(fun (fname, code_in_file) ->
        (fname, parse_functions code_in_file lambdas))
  in
  { files; lambdas }

let remove_overridden_functions ~move_to_original_file parsed =
  {
    parsed with
    files =
      (if move_to_original_file then (
         let addr_to_func = Hashtbl.create (module Int) in
         List.iter parsed.files ~f:(fun (_, funcs) ->
             List.iter funcs ~f:(fun f ->
                 Hashtbl.set addr_to_func ~key:f.func.address ~data:f));
         List.filter_map parsed.files ~f:(fun (fname, funcs) ->
             let funcs =
               List.filter_map funcs ~f:(fun f ->
                   Hashtbl.find_and_remove addr_to_func f.func.address)
             in
             if List.is_empty funcs then None else Some (fname, funcs)))
       else
         List.filter_map parsed.files ~f:(fun (fname, funcs) ->
             let funcs =
               List.filter funcs ~f:(fun f -> f.func.address = func_addr f)
             in
             if List.is_empty funcs then None else Some (fname, funcs)));
  }

let remove_readonly_versions parsed =
  if Ain.ain.vers < 12 then parsed
  else
    let kept = Hashtbl.create (module String) in
    let is_readonly_version (f : Ain.Function.t) =
      let same_type (f' : Ain.Function.t) =
        Poly.equal (Ain.Function.to_type f) (Ain.Function.to_type f')
      in
      match List.find (Hashtbl.find_multi kept f.name) ~f:same_type with
      | Some _ -> true
      | None ->
          Hashtbl.add_multi kept ~key:f.name ~data:f;
          false
    in
    let readonly_versions =
      Array.filter_map Ain.ain.func ~f:(fun f ->
          match f.kind with
          | Lambda -> None
          | _ -> if is_readonly_version f then Some f.id else None)
      |> Array.to_list
      |> Hash_set.of_list (module Int)
    in
    {
      parsed with
      files =
        List.map parsed.files ~f:(fun (fname, funcs) ->
            ( fname,
              List.filter funcs ~f:(fun f ->
                  not (Hash_set.mem readonly_versions f.func.id)) ));
    }

(* Fix out-of-function jumps in MangaGamer Rance 6 SP_CREATE_REAL() *)
let fix_mg_rance6_sp_create_real f =
  let { addr = func_top_addr; _ } = List.hd_exn f.code in
  let fixed = ref false in
  let rec filter_code = function
    | ({ txt = IFZ addr1; _ } as i1)
      :: ({ txt = RETURN; _ } as i2)
      :: ({ txt = JUMP addr2; end_addr = target; _ } as i3)
      :: rest
      when addr1 < func_top_addr && addr1 = addr2 ->
        fixed := true;
        { i1 with txt = IFZ target }
        :: i2
        :: { i3 with txt = JUMP target }
        :: filter_code rest
    | [] -> []
    | insn :: rest -> insn :: filter_code rest
  in
  let code = filter_code f.code in
  if !fixed then
    Stdio.eprintf "Warning: Fixed jump addresses in SP_CREATE_REAL()\n";
  { f with code }

(* Fix out-of-function jumps in MangaGamer Rance 6 SP_SET_CG_REAL() *)
let fix_mg_rance6_sp_set_cg_real f =
  let { addr = func_top_addr; _ } = List.hd_exn f.code in
  let fixed = ref false in
  let rec filter_code = function
    | ({ txt = IFZ addr1; _ } as i1)
      :: ({ txt = PUSH 0l; _ } as i2)
      :: ({ txt = RETURN; _ } as i3)
      :: ({ txt = JUMP addr2; end_addr = target; _ } as i4)
      :: rest
      when addr1 < func_top_addr && addr1 = addr2 ->
        fixed := true;
        { i1 with txt = IFZ target }
        :: i2 :: i3
        :: { i4 with txt = JUMP target }
        :: filter_code rest
    | [] -> []
    | insn :: rest -> insn :: filter_code rest
  in
  let code = filter_code f.code in
  if !fixed then
    Stdio.eprintf "Warning: Fixed jump addresses in SP_SET_CG_REAL()\n";
  { f with code }

let fix_or_remove_known_broken_functions parsed =
  let is_broken_function = function
    (* Rance 03: Calling GlobalGameTimer::setSkipFunction(string) with (int, string) *)
    | "DJCPP\\tester\\_TestLibrary.jaf", "test_Timer"
    (* Evenicle: Calling array@int.Find() with string argument *)
    | "プログラム\\汎用クラス\\簡略処理.jaf", "FindStringArray"
    | "プログラム\\汎用クラス\\簡略処理.jaf", "EraseValueStringArray" ->
        true
    | _ -> false
  in
  let fix_function fname f =
    match (fname, f.func.name) with
    | "remaining.jaf", "SP_CREATE_REAL" -> fix_mg_rance6_sp_create_real f
    | "remaining.jaf", "SP_SET_CG_REAL" -> fix_mg_rance6_sp_set_cg_real f
    | _ -> f
  in
  {
    parsed with
    files =
      List.map parsed.files ~f:(fun (fname, funcs) ->
          ( fname,
            List.filter_map funcs ~f:(fun f ->
                if is_broken_function (fname, f.func.name) then (
                  Stdio.eprintf "Warning: Removing known broken function %s\n"
                    f.func.name;
                  None)
                else Some (fix_function fname f)) ));
  }
