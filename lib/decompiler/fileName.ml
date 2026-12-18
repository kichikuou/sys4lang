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

(* Heuristic source file naming for AIN files that lack a FNAM section
   (AIN v12+).

   Each file is named from the functions actually emitted into it (with
   template type arguments stripped):

   1. Class methods (including static methods):
      If the file contains any class methods, pick the class with the most
      methods (breaking ties by first appearance). Any "::" namespace
      qualifiers become subdirectories, e.g.
      "activity::detail::CActivity" -> "activity\detail\CActivity.jaf".

   2. Namespaced free functions:
      Otherwise, if the file contains any namespace-qualified free functions,
      pick the most frequent namespace (breaking ties by first appearance) and
      use its "::" components as subdirectories. For the file stem:
      - a single function uses its unqualified name;
      - multiple functions use their longest common token prefix (split on
        '_', '＿', '／') if it is at least 2 UTF-8 code points long;
      - otherwise fall back to the leaf component of the namespace
        (e.g. "activity\activity.jaf", "activity\detail\detail.jaf").

   3. Top-level free functions:
      Otherwise, choose the file stem from the free function names using the
      same single-function / token-LCP rule as above, falling back to the
      first function's name if no common prefix is found.

   Each path component is sanitized (forbidden characters and control bytes
   replaced with '_', leading/trailing whitespace and trailing dots stripped,
   truncated to [max_component_chars] UTF-8 code points, falling back to the
   original file number stem if empty or "."/".."). Path collisions (checked
   case-insensitively against reserved files and previously assigned paths)
   are resolved by appending "_2", "_3", etc. *)

open Base

let max_component_chars = 64

let utf8_length s =
  let len = String.length s in
  let rec loop i count =
    if i >= len then count
    else
      let d = Stdlib.String.get_utf_8_uchar s i in
      loop (i + Stdlib.Uchar.utf_decode_length d) (count + 1)
  in
  loop 0 0

let utf8_take s max_chars =
  let len = String.length s in
  let rec loop i count =
    if i >= len || count >= max_chars then String.prefix s i
    else
      let d = Stdlib.String.get_utf_8_uchar s i in
      loop (i + Stdlib.Uchar.utf_decode_length d) (count + 1)
  in
  loop 0 0

let is_token_sep u =
  match Stdlib.Uchar.to_int u with
  | 0x005F (* '_' *) | 0xFF3F (* '＿' *) | 0xFF0F (* '／' *) -> true
  | _ -> false

(* Split [s] into alternating token and separator strings, e.g.
   "AFL_Parts_Add" -> ["AFL"; "_"; "Parts"; "_"; "Add"]. *)
let split_tokens s =
  let len = String.length s in
  let rec loop start i acc =
    if i >= len then List.rev (String.sub s ~pos:start ~len:(len - start) :: acc)
    else
      let d = Stdlib.String.get_utf_8_uchar s i in
      let step = Stdlib.Uchar.utf_decode_length d in
      if
        Stdlib.Uchar.utf_decode_is_valid d
        && is_token_sep (Stdlib.Uchar.utf_decode_uchar d)
      then
        let tok = String.sub s ~pos:start ~len:(i - start) in
        let sep = String.sub s ~pos:i ~len:step in
        loop (i + step) (i + step) (sep :: tok :: acc)
      else loop start (i + step) acc
  in
  loop 0 0 []

let is_sep_string s =
  String.equal s "_" || String.equal s "＿" || String.equal s "／"

let rec common_prefix_list a b =
  match (a, b) with
  | x :: xs, y :: ys when String.equal x y -> x :: common_prefix_list xs ys
  | _ -> []

let strip_trailing_seps tokens =
  List.rev tokens
  |> List.drop_while ~f:(fun s -> String.is_empty s || is_sep_string s)
  |> List.rev

let choose_from_free_names = function
  | [] -> None
  | [ single ] -> Some single
  | first :: rest ->
      let common =
        List.fold rest ~init:(split_tokens first) ~f:(fun acc name ->
            common_prefix_list acc (split_tokens name))
        |> strip_trailing_seps |> String.concat
      in
      if utf8_length common >= 2 then Some common else None

let split_namespace name =
  let len = String.length name in
  let rec loop start i acc =
    if i >= len - 1 then
      List.rev (String.sub name ~pos:start ~len:(len - start) :: acc)
    else if Char.equal name.[i] ':' && Char.equal name.[i + 1] ':' then
      loop (i + 2) (i + 2) (String.sub name ~pos:start ~len:(i - start) :: acc)
    else loop start (i + 1) acc
  in
  loop 0 0 []

let sanitize_component ~fallback s =
  let replaced =
    String.map s ~f:(function
      | '/' | '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|' -> '_'
      | c when Char.to_int c < 0x20 -> '_'
      | c -> c)
  in
  let trim s =
    let s = String.lstrip s in
    String.rstrip s ~drop:(function
      | ' ' | '\t' | '\r' | '\n' | '.' -> true
      | _ -> false)
  in
  let trimmed =
    trim replaced |> fun s -> utf8_take s max_component_chars |> trim
  in
  if
    String.is_empty trimmed || String.equal trimmed "."
    || String.equal trimmed ".."
  then fallback
  else trimmed

type owner = Class of string | Namespace of string * string | Free of string

let classify_function (f : Decompiled.function_t) =
  match f.struc with
  | Some s -> Class (Template.base_name s.name)
  | None -> (
      match ClassDecl.static_method f.func with
      | Some (s, _) -> Class (Template.base_name s.name)
      | None -> (
          let base = Template.base_name f.func.name in
          match Common.Util.parse_qualified_name base with
          | Some ns, name -> Namespace (ns, name)
          | None, name -> Free name))

let infer_path_from_owners owners =
  let class_stats = Hashtbl.create (module String) in
  let ns_stats = Hashtbl.create (module String) in
  let free_names = ref [] in
  List.iteri owners ~f:(fun idx owner ->
      match owner with
      | Class name ->
          Hashtbl.update class_stats name ~f:(function
            | None -> (1, idx)
            | Some (cnt, first_idx) -> (cnt + 1, first_idx))
      | Namespace (ns, short_name) ->
          Hashtbl.update ns_stats ns ~f:(function
            | None -> (1, idx, [ short_name ])
            | Some (cnt, first_idx, names) ->
                (cnt + 1, first_idx, short_name :: names))
      | Free name -> free_names := name :: !free_names);
  if not (Hashtbl.is_empty class_stats) then
    let best_class, _ =
      Hashtbl.fold class_stats
        ~init:("", (0, Int.max_value))
        ~f:(fun ~key ~data:(cnt, first_idx) (best_k, (best_cnt, best_idx)) ->
          if cnt > best_cnt || (cnt = best_cnt && first_idx < best_idx) then
            (key, (cnt, first_idx))
          else (best_k, (best_cnt, best_idx)))
    in
    match List.rev (split_namespace best_class) with
    | base :: rev_dirs -> (List.rev rev_dirs, Some base)
    | [] -> ([], Some best_class)
  else if not (Hashtbl.is_empty ns_stats) then
    let best_ns, (_, _, rev_names) =
      Hashtbl.fold ns_stats
        ~init:("", (0, Int.max_value, []))
        ~f:(fun
            ~key
            ~data:(cnt, first_idx, names)
            (best_k, (best_cnt, best_idx, best_names))
          ->
          if cnt > best_cnt || (cnt = best_cnt && first_idx < best_idx) then
            (key, (cnt, first_idx, names))
          else (best_k, (best_cnt, best_idx, best_names)))
    in
    let dirs = split_namespace best_ns in
    let base =
      match choose_from_free_names (List.rev rev_names) with
      | Some name -> Some name
      | None -> List.last dirs
    in
    (dirs, base)
  else
    let free_names = List.rev !free_names in
    let base =
      match choose_from_free_names free_names with
      | Some name -> Some name
      | None -> List.hd free_names
    in
    ([], base)

let assign_names ~reserved ~funcs files =
  let used = Hash_set.create (module String) in
  List.iter reserved ~f:(fun name -> Hash_set.add used (String.lowercase name));
  let make_path dirs base =
    let parts = dirs @ [ base ^ ".jaf" ] in
    String.concat ~sep:"\\" parts
  in
  let reserve dirs base =
    let rec try_name suffix =
      let base' =
        match suffix with 1 -> base | n -> Printf.sprintf "%s_%d" base n
      in
      let path = make_path dirs base' in
      let key = String.lowercase path in
      if Hash_set.mem used key then try_name (suffix + 1)
      else (
        Hash_set.add used key;
        path)
    in
    try_name 1
  in
  List.map files ~f:(fun (orig_fname, payload) ->
      let fallback = Stdlib.Filename.remove_extension orig_fname in
      let owners = List.map (funcs payload) ~f:classify_function in
      let raw_dirs, raw_base = infer_path_from_owners owners in
      let dirs = List.map raw_dirs ~f:(sanitize_component ~fallback:"_") in
      let base =
        match raw_base with
        | Some name -> sanitize_component ~fallback name
        | None -> fallback
      in
      (reserve dirs base, payload))
