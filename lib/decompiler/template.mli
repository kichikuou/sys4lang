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

(* The restoration of templates. An AIN has no templates. It has their
   instances, whose names have type arguments: "Pair<string, int>@Set",
   "Registry@Set<string>". The instances of a template are printed once, as
   the template, with type parameters in place of the types that differ
   between the instances. *)

(** The name of a type in the source. *)
type type_name =
  | Named of string * type_name list  (** A name and its type arguments. *)
  | Reference of type_name
  | Parameter of int  (** A type parameter of the template, from 0. *)

(** Parses the name of a type. The qualifier readonly is not a part of the name
    in the source, and is removed. *)
val parse_type_name : string -> type_name

(** The name in the source. A template with one type parameter names it T, and a
    template with [nr_params] type parameters names them T1, T2, .... *)
val type_name_to_string : ?nr_params:int -> type_name -> string

(** A list of type arguments in brackets. *)
val argument_list : string list -> string

type piece = Literal of string | Arguments of type_name list

(** Splits a name with type arguments at its lists of type arguments:
    "Pair<string, int>@Set" is
    [Literal "Pair"; Arguments [string; int]; Literal "@Set"]. None if the name
    has no well-formed list of type arguments. *)
val pieces : string -> piece list option

(** [name] without its lists of type arguments. *)
val base_name : string -> string

(** A name as an instance of a template. *)
type instance = {
  template : string * int * int;
      (** Identifies the template: the name without type arguments, the number
          of type arguments, and [nr_params]. *)
  arguments : type_name list;
}

(** [nr_params] is the number of parameters of the function or the delegate.
    Templates of the same name with the same number of parameters are not
    distinguished here. None if [name] has no type arguments, or if the AIN has
    no templates. *)
val instance_of : string -> nr_params:int -> instance option

(** How the printer prints the names of types. *)
module Names : sig
  type t

  (** Names are printed as they are. *)
  val plain : t

  (** Each name is recorded, and a hole is printed in its place. *)
  val holes : unit -> t

  (** Each name is replaced with the next string of the list. *)
  val filled : string list -> t

  val is_plain : t -> bool

  (** The string to print for the name [t]. [param] is given when [t] is the
      type argument of that position in the name of the declaration that is
      being printed. *)
  val print : t -> ?param:int -> type_name -> string

  (** The recorded names, in the order of printing. *)
  val recorded : t -> type_name list
end

(** An instance printed with holes. *)
type recording = {
  arguments : type_name list;  (** The type arguments of the instance. *)
  text : string;
  names : type_name list;  (** The names of the holes. *)
}

(** Sorts the instances of the templates of one name into templates. Instances
    belong to one template if their texts are the same, and each hole has one
    name in terms of the type parameters that gives its names in all the
    instances. Returns the first instance of each template, with the strings
    that fill its holes. *)
val restore : ('a * recording) list -> ('a * string list) list
