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
type hook_kind = Preset | Postset | Post

type accessors =
  | Auto of accessor_kind list
  | Bodies of (accessor_kind * function_t) list

type property = {
  name : string;
  is_event : bool;
  type_ : Ain.type_t;
  accessors : accessors;
  hooks : (hook_kind * function_t) list;
  backing_field : variable option;
}

type member =
  | Field of variable
  | Event of string * variable
  | Property of property

type t = { struc : struct_t; members : member list; methods : function_t list }

let strip_class_name s =
  match String.lsplit2 s ~on:'@' with None -> s | Some (_, right) -> right

type part = Accessor of accessor_kind | Hook of hook_kind

(* The property name and the kind of an accessor or a hook. *)
let part_of (f : Ain.Function.t) =
  match f.kind with
  | Getter name -> Some (strip_class_name name, Accessor Get)
  | Setter name -> Some (strip_class_name name, Accessor Set)
  | Adder name -> Some (strip_class_name name, Accessor Add)
  | Remover name -> Some (strip_class_name name, Accessor Remove)
  | Normal when Ain.ain.vers >= 12 ->
      let name = strip_class_name f.name in
      List.find_map
        [ ("::preset", Preset); ("::postset", Postset); ("::post", Post) ]
        ~f:(fun (suffix, kind) ->
          Option.map (String.chop_suffix name ~suffix) ~f:(fun p ->
              (p, Hook kind)))
  | Normal | Label | Lambda -> None

let in_class_decl (f : function_t) =
  Option.is_some f.struc && Option.is_some (part_of f.func)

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

let save_name (v : Ain.Variable.t) =
  if Ain.ain.vers >= 12 && not (String.equal v.save_name v.name) then
    Some v.save_name
  else None

let member_save_name = function
  | Field v | Event (_, v) | Property { backing_field = Some v; _ } ->
      save_name v.v
  | Property { backing_field = None; _ } -> None

(* The struct and the name of a static method "Struct::name". A "::" inside
   type arguments does not separate the names. *)
let static_method (f : Ain.Function.t) =
  let depth = ref 0 and sep = ref None in
  String.iteri f.name ~f:(fun i c ->
      match c with
      | '<' -> Int.incr depth
      | '>' -> Int.decr depth
      | ':' when !depth = 0 && i > 0 && Char.equal f.name.[i - 1] ':' ->
          sep := Some (i - 1)
      | _ -> ());
  match (f.kind, !sep) with
  | Normal, Some i when Ain.ain.vers >= 12 ->
      Option.map
        (Hashtbl.find Ain.ain.struct_by_name (String.prefix f.name i))
        ~f:(fun struc -> (struc, String.drop_prefix f.name (i + 2)))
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

(* A call of [hook] with the arguments that satisfy [args]. *)
let is_hook_call (hook : function_t option) args = function
  | Expression (Call (Method (Page StructPage, f), args')) ->
      Option.exists hook ~f:(fun h -> phys_equal h.func f)
      && List.length args = List.length args'
      && List.for_all2_exn args args' ~f:(fun p e -> p e)
  | _ -> false

(* get { return this.<P>; } *)
let is_auto_getter name getter =
  match accessor_statements getter with
  | [ Return (Some e) ] -> is_backing_field name e
  | _ -> false

(* set { this.<P> = value; }, with the calls of the hooks:

   this.P::preset(value);
   T tmp = this.<P>;
   this.<P> = value;
   this.P::postset(tmp); *)
let is_auto_setter name ~preset ~postset (setter : function_t) =
  let value = setter.func.vars.(0) in
  let is_assignment = function
    | Expression (AssignOp (_, Var (StructPage, field), e)) ->
        String.equal field.name (backing_field_name name) && is_local value e
    | _ -> false
  in
  let rest =
    match accessor_statements setter with
    | s :: rest when Option.is_some preset ->
        if is_hook_call preset [ is_local value ] s then Some rest else None
    | stmts -> Some stmts
  in
  let is_postset_call tmp = is_hook_call postset [ is_local tmp ] in
  match (rest, postset) with
  | Some [ s ], None -> is_assignment s
  | Some [ VarDecl (tmp, Some (_, e)); s; call ], Some _ ->
      is_backing_field name e && is_assignment s && is_postset_call tmp call
  (* T tmp; tmp = this.<P>; for a struct T *)
  | ( Some
        [
          VarDecl (tmp, None);
          Expression (AssignOp (_, Var (LocalPage, tmp'), e));
          s;
          call;
        ],
      Some _ ) ->
      phys_equal tmp tmp' && is_backing_field name e && is_assignment s
      && is_postset_call tmp call
  | _ -> false

(* add { this.<E> += value; } and remove { this.<E> -= value; }, with the call
   of the hook post. *)
let is_auto_event_accessor name op ~post (accessor : function_t) =
  let value = accessor.func.vars.(0) in
  let is_update = function
    | Expression (BinaryOp (op', e, e')) ->
        Poly.equal op op' && is_backing_field name e && is_local value e'
    | _ -> false
  in
  match (accessor_statements accessor, post) with
  | [ s ], None -> is_update s
  | [ s; call ], Some _ -> is_update s && is_hook_call post [] call
  | _ -> false

type group = {
  name : string;
  accessors : (accessor_kind * function_t) list;
  hooks : (hook_kind * function_t) list;
  auto_field : variable option;
      (* The backing field if the accessors are auto-implemented. *)
}

let make_group (struc : struct_t) name parts =
  let accessors =
    List.filter_map parts ~f:(function
      | Accessor k, f -> Some (k, f)
      | _ -> None)
  and hooks =
    List.filter_map parts ~f:(function Hook k, f -> Some (k, f) | _ -> None)
  in
  let hook kind =
    List.find_map hooks ~f:(fun (k, f) ->
        if Poly.equal k kind then Some f else None)
  in
  let is_auto (kind, f) =
    match kind with
    | Get -> is_auto_getter name f
    | Set -> is_auto_setter name ~preset:(hook Preset) ~postset:(hook Postset) f
    | Add -> is_auto_event_accessor name DG_PLUSA ~post:(hook Post) f
    | Remove -> is_auto_event_accessor name DG_MINUSA ~post:(hook Post) f
  in
  let kinds = List.map accessors ~f:fst in
  let auto_field =
    if
      (not (List.is_empty accessors))
      && List.for_all accessors ~f:is_auto
      && not (List.contains_dup kinds ~compare:Poly.compare)
    then
      List.find struc.members ~f:(fun v ->
          String.equal v.v.name (backing_field_name name))
    else None
  in
  { name; accessors; hooks; auto_field }

(* The accessors and the hooks of the struct by property, in the order of their
   first functions. *)
let accessor_groups (struc : struct_t) =
  let parts =
    List.filter_map struc.methods ~f:(fun f ->
        if Option.is_none f.struc then None
        else
          Option.map (part_of f.func) ~f:(fun (name, part) -> (name, (part, f))))
  in
  List.fold parts ~init:[] ~f:(fun names (name, _) ->
      if List.mem names name ~equal:String.equal then names else name :: names)
  |> List.rev_map ~f:(fun name ->
      make_group struc name
        (List.filter_map parts ~f:(fun (n, a) ->
             if String.equal n name then Some a else None)))

(* The declared type of a property with accessor bodies. In AIN v11+, the
   accessors of a property of a struct, array, or delegate type take and
   return the object by reference. The property is declared with ref only if
   the calls show that its set accessor takes a reference. *)
let property_type setter_calls
    (accessors : (accessor_kind * Ain.Function.t) list) =
  let setter =
    List.find_map accessors ~f:(function Set, f -> Some f | _ -> None)
  in
  let t =
    match List.hd_exn accessors with
    | Get, f -> f.return_type
    | _, f -> (List.hd_exn (Ain.Function.args f)).type_
  in
  match t with
  | Ref ((Struct _ | Array _ | Delegate _) as t)
    when Ain.ain.vers >= 11
         && not
              (Option.exists setter
                 ~f:(SetterCalls.takes_reference setter_calls)) ->
      t
  | t -> t

let is_event_accessor = function Add | Remove -> true | Get | Set -> false

let property setter_calls (group : group) =
  let is_event =
    List.exists group.accessors ~f:(fun (k, _) -> is_event_accessor k)
  in
  match group.auto_field with
  | Some field ->
      {
        name = group.name;
        is_event;
        type_ = field.v.type_;
        accessors = Auto (List.map group.accessors ~f:fst);
        hooks = group.hooks;
        backing_field = Some field;
      }
  | None ->
      {
        name = group.name;
        is_event;
        type_ =
          property_type setter_calls
            (List.map group.accessors ~f:(fun (k, f) -> (k, f.func)));
        accessors = Bodies group.accessors;
        hooks = group.hooks;
        backing_field = None;
      }

let is_vtable (struc : struct_t) (v : variable) =
  (not (Array.is_empty struc.struc.interfaces))
  && String.equal v.v.name "<vtable>"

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
            | _ when is_vtable struc v -> None
            | Some name, _ -> Some (`Member (Event (name, v)))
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
    methods = List.filter struc.methods ~f:(fun f -> not (in_class_decl f));
  }

module Interface = struct
  type member =
    | Method of Ain.Function.t
    | Property of {
        name : string;
        type_ : Ain.type_t;
        accessors : accessor_kind list;
      }
    | Event of { name : string; type_ : Ain.type_t }

  type nonrec t = { struc : struct_t; members : member list }

  (* The slots of the implementations of [iface] in the vtable of
     [implementer]. The slots of an interface end where the slots of the next
     interface in the implements list begin. *)
  let slots (iface : Ain.Struct.t) (implementer : Ain.Struct.interface) =
    let struc = Ain.ain.strt.(implementer.struct_type) in
    let offset = implementer.vtable_offset in
    let limit =
      match
        Array.findi struc.interfaces ~f:(fun _ i -> i.struct_type = iface.id)
      with
      | Some (i, _) when i + 1 < Array.length struc.interfaces ->
          struc.interfaces.(i + 1).vtable_offset
      | _ -> Array.length struc.vtable
    in
    Array.sub struc.vtable ~pos:offset ~len:(limit - offset)
    |> Array.to_list
    |> List.map ~f:(fun id -> Ain.ain.func.(id))

  let same_function (f : Ain.Function.t) (f' : Ain.Function.t) =
    String.equal f.name f'.name
    && Poly.equal (Ain.Function.to_type f) (Ain.Function.to_type f')

  let restore setter_calls (struc : struct_t) =
    let funcs =
      match struc.struc.implementers with
      | [] -> []
      | implementer :: _ ->
          (* A readonly version of a method takes the next slot. *)
          slots struc.struc implementer
          |> List.remove_consecutive_duplicates ~equal:same_function
    in
    let accessor (f : Ain.Function.t) =
      match part_of f with
      | Some (name, Accessor kind) -> Some (name, kind)
      | _ -> None
    in
    let groups =
      List.group funcs ~break:(fun f f' ->
          match (accessor f, accessor f') with
          | Some (name, _), Some (name', _) -> not (String.equal name name')
          | _ -> true)
    in
    let members =
      List.map groups ~f:(fun group ->
          let f = List.hd_exn group in
          match accessor f with
          | None -> Method f
          | Some (name, kind) when is_event_accessor kind ->
              Event { name; type_ = (List.hd_exn (Ain.Function.args f)).type_ }
          | Some (name, _) ->
              let accessors =
                List.filter_map group ~f:(fun f ->
                    Option.map (accessor f) ~f:(fun (_, k) -> (k, f)))
              in
              Property
                {
                  name;
                  type_ = property_type setter_calls accessors;
                  accessors = List.map accessors ~f:fst;
                })
    in
    { struc; members }
end
