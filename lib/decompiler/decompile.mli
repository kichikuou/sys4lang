(* Copyright (C) 2024 kichikuou <KichikuouChrome@gmail.com>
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

type decompiled_ain = {
  structs : Decompiled.struct_t array;
  globals : Decompiled.variable list;
  global_lambdas : Decompiled.function_t list;
  enums : Decompiled.enum_t array;
  hll_types : HllTypes.t;
  setter_calls : SetterCalls.t;
  srcs : (string * Decompiled.function_t list) list;
  ain_minor_version : int;
}

val decompile :
  move_to_original_file:bool -> continue_on_error:bool -> decompiled_ain

val inspect : string -> print_addr:bool -> unit

val export :
  print_addr:bool ->
  decompiled_ain ->
  string ->
  (string -> Buffer.t -> unit) ->
  unit
