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
open Type

type form = { mutable leaves_argument : bool; mutable takes_reference : bool }
type t = (int, form) Hashtbl.t

let create () = Hashtbl.create (module Int)

let record t (setter : Ain.Function.t) ~leaves_argument =
  match Ain.Function.arg_types setter with
  | [ Ref (Struct _ | Array _ | Delegate _) ] ->
      let form =
        Hashtbl.find_or_add t setter.id ~default:(fun () ->
            { leaves_argument = false; takes_reference = false })
      in
      if leaves_argument then form.leaves_argument <- true
      else form.takes_reference <- true
  | _ -> ()

let takes_reference t (setter : Ain.Function.t) =
  match Hashtbl.find t setter.id with
  | Some form -> form.takes_reference && not form.leaves_argument
  | None -> false
