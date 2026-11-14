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

(* The declarations and functions that the decompiler restores from the AIN. *)

open Base
open Loc
open Ast

type variable = {
  v : Ain.Variable.t;
  dims : Ast.expr list;
  initval : Ast.expr option;
}

let from_ain_variable (v : Ain.Variable.t) =
  let initval =
    Option.map v.init_val ~f:(function
      | Ain.Variable.Int n -> (
          match v.type_ with
          | Bool -> UnaryOp (ITOB, Number n)
          | Ref _ -> Load (Var (GlobalPage, Ain.ain.glob.(Int32.to_int_exn n)))
          | _ -> Number n)
      | String s -> String s
      | Float f -> Float f
      | Void -> Null)
  in
  { v; dims = []; initval }

type function_t = {
  func : Ain.Function.t;
  struc : Ain.Struct.t option;
  name : string;
  body : Ast.statement loc;
  lambdas : function_t list;
}

type struct_t = {
  struc : Ain.Struct.t;
  mutable members : variable list;
  mutable methods : function_t list;
  mutable initval_lambdas : function_t list;
}

type enum_t = { name : string; mutable values : (string * int32) list }
