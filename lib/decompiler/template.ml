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

type type_name =
  | Named of string * type_name list
  | Reference of type_name
  | Parameter of int

let equal_type_name : type_name -> type_name -> bool = Poly.equal

(* Words, and the punctuation "<", ">" and ",". *)
let tokens s =
  String.concat_map s ~f:(function
    | ('<' | '>' | ',') as c -> Printf.sprintf " %c " c
    | c -> String.of_char c)
  |> String.split ~on:' '
  |> List.filter ~f:(Fn.non String.is_empty)

(* The type arguments at the head of [tokens], after "<". Returns them with
   the tokens after ">". *)
let rec parse_arguments s tokens =
  let t, rest = parse_tokens s tokens in
  match rest with
  | "," :: rest ->
      let ts, rest = parse_arguments s rest in
      (t :: ts, rest)
  | ">" :: rest -> ([ t ], rest)
  | _ -> Printf.failwithf "malformed type name: %s" s ()

and parse_tokens s = function
  | "readonly" :: rest -> parse_tokens s rest
  | "ref" :: rest ->
      let t, rest = parse_tokens s rest in
      (Reference t, rest)
  | name :: "<" :: rest ->
      let ts, rest = parse_arguments s rest in
      (Named (name, ts), rest)
  | name :: rest when not (List.mem [ "<"; ">"; "," ] name ~equal:String.equal)
    ->
      (Named (name, []), rest)
  | _ -> Printf.failwithf "malformed type name: %s" s ()

let parse_type_name s =
  match parse_tokens s (tokens s) with
  | t, [] -> t
  | _ -> Printf.failwithf "malformed type name: %s" s ()

(* ">>" is a shift operator, so nested lists are closed with "> >". *)
let argument_list strings =
  let s = String.concat ~sep:", " strings in
  "<" ^ s ^ if String.is_suffix s ~suffix:">" then " >" else ">"

let rec type_name_to_string ?(nr_params = 0) = function
  | Named (name, []) -> name
  | Named (name, ts) ->
      name ^ argument_list (List.map ts ~f:(type_name_to_string ~nr_params))
  | Reference t -> "ref " ^ type_name_to_string ~nr_params t
  | Parameter _ when nr_params = 1 -> "T"
  | Parameter k -> Printf.sprintf "T%d" (k + 1)

type piece = Literal of string | Arguments of type_name list

let pieces name =
  (* The index of the ">" that closes the "<" before [i]. *)
  let rec closing i depth =
    if i >= String.length name then None
    else
      match name.[i] with
      | '<' -> closing (i + 1) (depth + 1)
      | '>' when depth = 0 -> Some i
      | '>' -> closing (i + 1) (depth - 1)
      | _ -> closing (i + 1) depth
  in
  let rec split start =
    let rest = String.drop_prefix name start in
    match String.index_from name start '<' with
    | None -> Some (if String.is_empty rest then [] else [ Literal rest ])
    | Some lt -> (
        match closing (lt + 1) 0 with
        | None -> None
        | Some gt ->
            let literal = String.sub name ~pos:start ~len:(lt - start) in
            let arguments = String.sub name ~pos:(lt + 1) ~len:(gt - lt - 1) in
            Option.map
              (split (gt + 1))
              ~f:(fun rest ->
                (if String.is_empty literal then [] else [ Literal literal ])
                @ Arguments
                    (fst
                       (parse_arguments arguments (tokens (arguments ^ " >"))))
                  :: rest))
  in
  if String.mem name '<' then Option.try_with (fun () -> split 0) |> Option.join
  else None

let base_name name =
  match pieces name with
  | None -> name
  | Some pieces ->
      String.concat
        (List.map pieces ~f:(function Literal s -> s | Arguments _ -> ""))

type instance = { template : string * int * int; arguments : type_name list }

let instance_of name ~nr_params =
  if Ain.ain.vers < 12 then None
  else
    Option.map (pieces name) ~f:(fun pieces ->
        let arguments =
          List.concat_map pieces ~f:(function
            | Literal _ -> []
            | Arguments ts -> ts)
        in
        {
          template = (base_name name, List.length arguments, nr_params);
          arguments;
        })

module Names = struct
  type t =
    | Plain
    | Holes of type_name list ref  (** In the reverse order of printing. *)
    | Filled of string Queue.t

  let plain = Plain
  let holes () = Holes (ref [])
  let filled strings = Filled (Queue.of_list strings)
  let is_plain = function Plain -> true | Holes _ | Filled _ -> false

  (* A character that the source does not have. *)
  let hole = "\x01"

  let print names ?param t =
    match names with
    | Plain -> type_name_to_string t
    | Holes r ->
        r := Option.value_map param ~default:t ~f:(fun k -> Parameter k) :: !r;
        hole
    | Filled q -> Queue.dequeue_exn q

  let recorded = function Holes r -> List.rev !r | Plain | Filled _ -> []
end

type recording = {
  arguments : type_name list;
  text : string;
  names : type_name list;
}

let is_primitive = function
  | Named (("int" | "float" | "string" | "bool" | "lint" | "void"), []) -> true
  | _ -> false

(* The name that gives [names] when the type parameters are replaced with
   the type arguments of each instance. [arguments] and [names] have one
   element for each instance. *)
let rec generalize (arguments : type_name list list) (names : type_name list) =
  (* The type parameter whose argument agrees with the name in all
     instances. *)
  let parameter ~agrees =
    let nr_params = List.length (List.hd_exn arguments) in
    List.find (List.range 0 nr_params) ~f:(fun k ->
        List.for_all2_exn names arguments ~f:(fun name args ->
            agrees name (List.nth_exn args k)))
    |> Option.map ~f:(fun k -> Parameter k)
  in
  (* A parameter of the type T of an object can have the type ref T in the
     instance. *)
  let agrees_as_parameter name arg =
    equal_type_name name arg
    ||
    match (name, arg) with
    | Reference t, Named _ -> equal_type_name t arg && not (is_primitive arg)
    | _ -> false
  in
  (* The names have the same form, and their parts are generalized. *)
  let same_form () =
    match names with
    | Reference _ :: _ ->
        List.map names ~f:(function Reference t -> Some t | _ -> None)
        |> Option.all
        |> Option.bind ~f:(generalize arguments)
        |> Option.map ~f:(fun t -> Reference t)
    | Named (name, ts) :: _ ->
        List.map names ~f:(function
          | Named (name', ts')
            when String.equal name name' && List.length ts = List.length ts' ->
              Some ts'
          | _ -> None)
        |> Option.all
        |> Option.bind ~f:(fun tss ->
            List.transpose_exn tss
            |> List.map ~f:(generalize arguments)
            |> Option.all)
        |> Option.map ~f:(fun ts -> Named (name, ts))
    | _ -> None
  in
  match names with
  | [] -> None
  | t :: rest when List.for_all rest ~f:(equal_type_name t) -> Some t
  | _ ->
      List.find_map
        [
          (fun () -> parameter ~agrees:equal_type_name);
          same_form;
          (fun () -> parameter ~agrees:agrees_as_parameter);
        ]
        ~f:(fun rule -> rule ())

(* The strings for the holes of the template of [recordings], if they are
   instances of one template. *)
let template_names (recordings : recording list) =
  let first = List.hd_exn recordings in
  if
    List.for_all recordings ~f:(fun r ->
        String.equal r.text first.text
        && List.length r.names = List.length first.names)
  then
    let arguments = List.map recordings ~f:(fun r -> r.arguments) in
    List.transpose_exn (List.map recordings ~f:(fun r -> r.names))
    |> List.map ~f:(generalize arguments)
    |> Option.all
    |> Option.map
         ~f:
           (List.map
              ~f:(type_name_to_string ~nr_params:(List.length first.arguments)))
  else None

let restore instances =
  (* An instance joins the first template that it fits. *)
  let rec add instance = function
    | [] -> [ [ instance ] ]
    | template :: rest ->
        let extended = template @ [ instance ] in
        if Option.is_some (template_names (List.map extended ~f:snd)) then
          extended :: rest
        else template :: add instance rest
  in
  List.fold instances ~init:[] ~f:(fun templates i -> add i templates)
  |> List.map ~f:(fun template ->
      ( fst (List.hd_exn template),
        Option.value_exn (template_names (List.map template ~f:snd)) ))
