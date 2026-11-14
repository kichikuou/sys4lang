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

open Decompiled

val format_float : float -> string
val escape_dq : string -> string

type debug_info

val create_debug_info : unit -> debug_info

(** The number of the parameters of a function in the source. *)
val nr_params : Ain.Variable.t list -> int

type project_t = { name : string; output_dir : string; ain_minor_version : int }

class code_printer :
  ?print_addr:bool ->
  ?dbginfo:debug_info ->
  ?enums:enum_t array ->
  string ->
object
  method get_buffer : Buffer.t
  method print_newline : unit
  method print_function : ?as_lambda:bool -> function_t -> unit

  (** Prints [items] with [print]. The items that are instances of one template
      are printed once, as the template, in place of the first of them.
      [instance] tells if an item is an instance of a template. *)
  method print_templates :
    'a.
    instance:('a -> Template.instance option) ->
    print:('a -> unit) ->
    'a list ->
    unit

  method print_class_decl : ClassDecl.t -> unit
  method print_interface_decl : ClassDecl.Interface.t -> unit
  method print_enum_decl : enum_t -> unit
  method print_functype_decl : string -> Ain.FuncType.t -> unit
  method print_globals : variable list -> function_t list -> unit
  method print_constants : unit
  method print_hll : HllTypes.t -> Ain.HLL.t -> unit
  method print_hll_inc : unit
  method print_inc : string list -> unit
  method print_pje : project_t -> unit
  method print_debug_info : unit
end
