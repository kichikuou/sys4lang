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

(* The declaration of a class in the source, restored from the members and
   the methods of a struct in the AIN. *)

type accessor_kind = Get | Set | Add | Remove
type hook_kind = Preset | Postset | Post

type accessors =
  | Auto of accessor_kind list
      (** The accessors that the compiler generates. The property has a backing
          field. *)
  | Bodies of (accessor_kind * Decompiled.function_t) list

type property = {
  name : string;
  is_event : bool;
  type_ : Ain.type_t;  (** The type in the declaration. *)
  accessors : accessors;
  hooks : (hook_kind * Decompiled.function_t) list;
  backing_field : Decompiled.variable option;
      (** The backing field of an auto-implemented property. Its initializer is
          the initializer of the property. *)
}

type member =
  | Field of Decompiled.variable
  | Event of string * Decompiled.variable
      (** An event without accessors, and its backing field. *)
  | Property of property

type t = {
  struc : Decompiled.struct_t;
  members : member list;  (** In the order of the declaration. *)
  methods : Decompiled.function_t list;
      (** The methods except accessors and hooks. A static method has no
          [struc]. *)
}

(** True if [func] is an accessor or a hook of a property or an event. The
    declaration of the class gives its body. *)
val in_class_decl : Decompiled.function_t -> bool

(** The name of the event whose backing field is [v]. *)
val event_name : Ain.Variable.t -> string option

(** The argument of the attribute save_name of a member, if the declaration has
    one. *)
val member_save_name : member -> string option

(** The argument of the attribute save_name of a variable, if the declaration
    has one. *)
val save_name : Ain.Variable.t -> string option

(** The struct and the name of the static method [func]. *)
val static_method : Ain.Function.t -> (Ain.Struct.t * string) option

val restore : SetterCalls.t -> Decompiled.struct_t -> t

(** The declaration of an interface, restored from the vtables of the structs
    that implement it. *)
module Interface : sig
  type member =
    | Method of Ain.Function.t
    | Property of {
        name : string;
        type_ : Ain.type_t;
        accessors : accessor_kind list;
      }
    | Event of { name : string; type_ : Ain.type_t }

  type t = { struc : Decompiled.struct_t; members : member list }

  val restore : SetterCalls.t -> Decompiled.struct_t -> t
end
