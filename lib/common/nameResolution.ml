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

open Base
open Jaf

(* What a name refers to. *)

type resolved_member =
  | MemberVar of variable
  | MemberFunctions of fundecl list (* the overloads; not empty *)
  | MemberProp of property

type resolved_name =
  | ResolvedLocal of variable
  (* A variable of an enclosing function, with the nesting depth. *)
  | ResolvedCaptured of int * variable
  | ResolvedGlobal of variable
  | ResolvedFunction of fundecl
  | ResolvedMember of jaf_struct * resolved_member
  | ResolvedLibrary of library
  | ResolvedSystem
  | ResolvedBuiltin of Bytecode.builtin
  | UnresolvedName

(* The member [name] of the class [s]. A static method is not a member of an
   object. *)
let find_member ctx (s : jaf_struct) name =
  match Hashtbl.find s.members name with
  | Some (MemberVariable v) -> Some (MemberVar v)
  | Some MemberMethod -> (
      match find_functions ctx (method_mangled_name s.name name) with
      | [] -> None
      | fs -> Some (MemberFunctions fs))
  | Some (MemberProperty p) -> Some (MemberProp p)
  | Some (MemberStaticMethod | MemberMethodTemplate _) | None -> None

let resolve_global ctx name =
  match Hashtbl.find ctx.globals name with
  | Some g -> ResolvedGlobal g
  | None -> (
      match find_function ctx name with
      | Some f -> ResolvedFunction f
      | None -> (
          match Hashtbl.find ctx.libraries name with
          | Some l -> ResolvedLibrary l
          | None -> UnresolvedName))

(* The variable [name] of a function that encloses the lambda of the
   environment [env]. [outer] are the environments of the enclosing functions,
   innermost first. *)
let find_captured (env : environment) (outer : environment list) name =
  let rec find depth (env : environment) outer =
    match (env#current_function, outer) with
    | Some { is_lambda = true; _ }, (next : environment) :: rest -> (
        match next#get_local name with
        | Some v -> Some (depth, v)
        | None -> find (depth + 1) next rest)
    | _ -> None
  in
  find 1 env outer

(* The meaning of the identifier [name]. [envs] are the environments of the
   current function and of the functions that enclose it, innermost first. A
   lambda of AIN v11+ sees the variables of the enclosing functions. *)
let resolve ctx (envs : environment list) name =
  let env, outer =
    match envs with
    | env :: outer -> (env, outer)
    | [] -> failwith "no environment"
  in
  let captured () =
    if ctx.version >= 1100 then find_captured env outer name else None
  in
  match name with
  | "system" when not (Hashtbl.mem ctx.libraries "system") -> ResolvedSystem
  | "assert" ->
      ResolvedBuiltin
        (Option.value_exn (Bytecode.builtin_function_of_string "assert"))
  | _ -> (
      match env#get_local name with
      | Some v -> ResolvedLocal v
      | None -> (
          match captured () with
          | Some (depth, v) -> ResolvedCaptured (depth, v)
          | None -> (
              let member =
                match env#current_class with
                | Some (Struct (s_name, _)) ->
                    let s = Hashtbl.find_exn ctx.structs s_name in
                    Option.map (find_member ctx s name) ~f:(fun m -> (s, m))
                | _ -> None
              in
              match member with
              | Some (s, m) -> ResolvedMember (s, m)
              | None -> resolve_global ctx name)))
