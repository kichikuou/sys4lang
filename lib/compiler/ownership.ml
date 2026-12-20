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

(* The ownership of objects in AIN v11 and later.

   Strings, structs, arrays, and delegates are objects with reference counts
   on the heap. A value of these types on the stack is the heap index of an
   object, and is either borrowed or owned. A borrowed value is the object of
   a variable, and its consumer does not release it. An owned value is a new
   reference, and its consumer releases it. A consumer that needs an owned
   value makes a copy of a borrowed value with A_REF. A consumer that needs a
   reference takes the object as it is. *)

open Common
open Jaf

(* The types whose values are objects. *)
let is_object_type = function
  | String | Struct _ | Array _ | Delegate _ -> true
  | _ -> false

(* An object, or a reference to an object. *)
let holds_object = function Ref t -> is_object_type t | t -> is_object_type t

(* A cast of an interface value to a class gives the object of the interface
   value, which the interface value keeps. *)
let is_class_cast_of_interface (e : expression) =
  match e.node with
  | AsCast ({ ty = IFace _; _ }, { ty = Struct _; _ }) -> true
  | _ -> false

(* True if the value of [e] is borrowed. The values of variables, members,
   elements, this, and temporary variables are borrowed. A "?." chain is NULL
   or the value of its body. Any other value is owned. *)
let rec is_borrowed (e : expression) =
  match e.node with
  | Ident _ | Member (_, _, ClassVariable _) | Subscript _ | This | DummyRef _
    ->
      true
  | Seq (_, b) | NullCond (_, b) -> is_borrowed b
  | NullCoalesce (a, b) -> is_borrowed a && is_borrowed b
  | _ -> is_class_cast_of_interface e

(* True if [e] makes a new object. When a consumer takes such an object as a
   reference, a temporary variable holds the object until the end of the full
   expression. *)
let is_temporary_object (e : expression) =
  match e.node with
  | _ when is_class_cast_of_interface e -> false
  | Call _ | Binary _ | ConstString _ | Ternary _ | Cast _
  | Member (_, _, ClassProperty _) ->
      is_object_type e.ty
  | _ -> false
