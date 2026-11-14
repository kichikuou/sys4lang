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
(* The forms of the calls of set accessors.

   In AIN v11+, the set accessor of a property of a struct, array, or
   delegate type takes the object by reference, also when the property is
   declared without ref. A call of the set accessor of a property declared
   without ref leaves the object on the stack, and a call of the set accessor
   of a property declared with ref does not. *)

type t

val create : unit -> t

(** [record t setter ~leaves_argument] records a call of [setter]. *)
val record : t -> Ain.Function.t -> leaves_argument:bool -> unit

(** True if a call of [setter] does not leave its argument on the stack, and no
    call leaves it. *)
val takes_reference : t -> Ain.Function.t -> bool
