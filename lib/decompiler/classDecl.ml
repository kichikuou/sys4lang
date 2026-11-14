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
open Loc
open Type
open Ast
open Decompiled

type accessor_kind = Get | Set | Add | Remove

type accessors =
  | Auto of accessor_kind list
  | Bodies of (accessor_kind * function_t) list

type property = {
  name : string;
  is_event : bool;
  type_ : Ain.type_t;
  accessors : accessors;
}

type member =
  | Field of variable
  | Event of string * Ain.Variable.t
  | Property of property

type t = { struc : struct_t; members : member list; methods : function_t list }

let strip_class_name s =
  match String.lsplit2 s ~on:'@' with None -> s | Some (_, right) -> right

(* The property name and the kind of an accessor. *)
let accessor_of (f : function_t) =
  match f.func.kind with
  | Getter name -> Some (strip_class_name name, Get)
  | Setter name -> Some (strip_class_name name, Set)
  | Adder name -> Some (strip_class_name name, Add)
  | Remover name -> Some (strip_class_name name, Remove)
  | Normal | Label | Lambda -> None

let is_accessor f = Option.is_some (accessor_of f)

(* The compiler stores the value of an auto-implemented property and of an
   event without accessors in a member named "<name>". *)
let backing_field_name name = "<" ^ name ^ ">"

let event_name (v : Ain.Variable.t) =
  match v.type_ with
  | Delegate _ ->
      Option.bind
        (String.chop_prefix v.name ~prefix:"<")
        ~f:(String.chop_suffix ~suffix:">")
  | _ -> None

(* The statements of an accessor, without the return at the end. *)
let accessor_statements (f : function_t) =
  (match f.body.txt with Block stmts -> List.rev stmts | _ -> [ f.body ])
  |> List.filter_map ~f:(fun stmt ->
      match stmt.txt with Return None -> None | s -> Some s)

let rec strip_ref = function
  | Copy e | RefTo (Pointee e) -> strip_ref e
  | RefTo lval -> Load lval
  | e -> e

let is_backing_field name e =
  match strip_ref e with
  | Load (Var (StructPage, field)) ->
      String.equal field.name (backing_field_name name)
  | _ -> false

let is_local var e =
  match strip_ref e with
  | Load (Var (LocalPage, v)) -> phys_equal v var
  | _ -> false

(* get { return this.<P>; } *)
let is_auto_getter name getter =
  match accessor_statements getter with
  | [ Return (Some e) ] -> is_backing_field name e
  | _ -> false

(* set { this.<P> = value; } *)
let is_auto_setter name (setter : function_t) =
  match accessor_statements setter with
  | [ Expression (AssignOp (_, Var (StructPage, field), e)) ] ->
      String.equal field.name (backing_field_name name)
      && is_local setter.func.vars.(0) e
  | _ -> false

type group = {
  name : string;
  accessors : (accessor_kind * function_t) list;
  auto_field : variable option;
      (* The backing field if the accessors are auto-implemented. *)
}

let make_group (struc : struct_t) name accessors =
  let find kind =
    List.find_map accessors ~f:(fun (k, f) ->
        if Poly.equal k kind then Some f else None)
  in
  let auto_field =
    match (find Get, find Set) with
    | Some getter, Some setter when List.length accessors = 2 ->
        List.find struc.members ~f:(fun v ->
            String.equal v.v.name (backing_field_name name)
            && Option.is_none v.initval && is_auto_getter name getter
            && is_auto_setter name setter)
    | _ -> None
  in
  { name; accessors; auto_field }

(* The accessors of the struct by property, in the order of their first
   accessors. *)
let accessor_groups (struc : struct_t) =
  let accessors =
    List.filter_map struc.methods ~f:(fun f ->
        Option.map (accessor_of f) ~f:(fun (name, kind) -> (name, (kind, f))))
  in
  List.fold accessors ~init:[] ~f:(fun names (name, _) ->
      if List.mem names name ~equal:String.equal then names else name :: names)
  |> List.rev_map ~f:(fun name ->
      make_group struc name
        (List.filter_map accessors ~f:(fun (n, a) ->
             if String.equal n name then Some a else None)))

(* The declared type of a property with accessor bodies. In AIN v11+, the
   accessors of a property of a struct, array, or delegate type take and
   return the object by reference. The property is declared with ref only if
   the calls show that its set accessor takes a reference. *)
let property_type setter_calls (group : group) =
  let setter =
    List.find_map group.accessors ~f:(function
      | Set, f -> Some f.func
      | _ -> None)
  in
  let t =
    match List.hd_exn group.accessors with
    | Get, f -> f.func.return_type
    | _, f -> (List.hd_exn (Ain.Function.args f.func)).type_
  in
  match t with
  | Ref ((Struct _ | Array _ | Delegate _) as t)
    when Ain.ain.vers >= 11
         && not
              (Option.exists setter
                 ~f:(SetterCalls.takes_reference setter_calls)) ->
      t
  | t -> t

let property setter_calls (group : group) =
  let is_event =
    List.exists group.accessors ~f:(function
      | (Add | Remove), _ -> true
      | _ -> false)
  in
  match group.auto_field with
  | Some field ->
      {
        name = group.name;
        is_event;
        type_ = field.v.type_;
        accessors = Auto (List.map group.accessors ~f:fst);
      }
  | None ->
      {
        name = group.name;
        is_event;
        type_ = property_type setter_calls group;
        accessors = Bodies group.accessors;
      }

let restore setter_calls (struc : struct_t) =
  let groups = accessor_groups struc in
  let property g = Property (property setter_calls g) in
  let items =
    List.filter_map struc.members ~f:(fun v ->
        match
          List.find groups ~f:(fun g ->
              Option.exists g.auto_field ~f:(fun field -> phys_equal field v))
        with
        | Some g -> Some (`Auto g)
        | None -> (
            match (event_name v.v, v.v.type_) with
            | Some name, _ -> Some (`Member (Event (name, v.v)))
            | None, Void -> None
            | None, _ -> Some (`Member (Field v))))
  in
  (* The compiler allocates the members and the accessors in the order of the
     declaration. A property without a backing field comes before the next
     auto-implemented property if its accessors come first. *)
  let rec merge items groups =
    match (items, groups) with
    | [], _ -> List.map groups ~f:property
    | `Auto _ :: _, g :: groups' when Option.is_none g.auto_field ->
        property g :: merge items groups'
    | `Auto g :: items', _ ->
        property g
        :: merge items'
             (List.filter groups ~f:(fun g' -> not (phys_equal g g')))
    | `Member m :: items', _ -> m :: merge items' groups
  in
  {
    struc;
    members = merge items groups;
    methods = List.filter struc.methods ~f:(fun f -> not (is_accessor f));
  }
