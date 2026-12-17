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

open Common
open Base
open Jaf

(* Makes the bodies of the auto-implemented accessors of properties and
   events. The types of the declarations must be resolved. The bodies refer to
   the backing field and to the hooks by their declarations, not by name.

     get:    return this.<P>;
     set:    this.P::preset(value);     (if the property has a preset hook)
             T tmp = this.<P>;          (if the property has a postset hook)
             this.<P> = value;          ("<-" for a reference or an interface)
             this.P::postset(tmp);      (if the property has a postset hook)
     add:    this.<E> += value;
             this.E::post();            (if the event has a post hook)
     remove: this.<E> -= value;
             this.E::post();            (if the event has a post hook) *)

let accessor_body (p : property) (field : variable) (a : accessor) =
  let loc = a.func.loc in
  let stmt node = { node; delete_vars = []; loc } in
  let expr node = make_expr ~loc node in
  let this_field () =
    expr (Member (expr This, field.name, ClassVariable field))
  in
  let ident name = expr (Ident (name, UnresolvedIdent)) in
  let hook kind = List.find p.accessors ~f:(fun h -> Poly.equal h.kind kind) in
  let call_hook kind args =
    Option.map (hook kind) ~f:(fun h ->
        let callee =
          expr (Member (expr This, h.func.name, ClassMethod h.func))
        in
        stmt
          (Expression
             (expr
                (Call (callee, List.map args ~f:Option.some, UnresolvedCall)))))
    |> Option.to_list
  in
  let assign op =
    stmt (Expression (expr (Assign (op, this_field (), ident "value"))))
  in
  match a.kind with
  | Get -> [ stmt (Return (Some (this_field ()))) ]
  | Set ->
      let set =
        match field.type_spec.ty with
        | Ref _ | IFace _ -> stmt (RefAssign (this_field (), ident "value"))
        | _ -> assign EqAssign
      in
      let save_old_value =
        match hook Postset with
        | None -> []
        | Some _ ->
            let ty = match field.type_spec.ty with Ref t -> t | t -> t in
            let typespec = { ty; location = p.type_spec.location } in
            let tmp =
              {
                field with
                name = "tmp";
                kind = LocalVar;
                type_spec = typespec;
                initval = Some (this_field ());
                index = None;
                save_name = None;
                is_private = false;
              }
            in
            [
              stmt
                (Declarations
                   {
                     decl_loc = loc;
                     is_const_decls = false;
                     typespec;
                     vars = [ tmp ];
                   });
            ]
      in
      call_hook Preset [ ident "value" ]
      @ save_old_value @ [ set ]
      @ call_hook Postset [ ident "tmp" ]
  | Add -> assign PlusAssign :: call_hook Post []
  | Remove -> assign MinusAssign :: call_hook Post []
  | Preset | Postset | Post -> []

(* Gives a body to the accessor [a] of [p] if it is auto-implemented. *)
let generate_accessor (p : property) (a : accessor) =
  match p.backing_field with
  | Some field when a.is_auto && Option.is_none a.func.body ->
      a.func.body <- Some (accessor_body p field a)
  | _ -> ()

(* Gives a body to each auto-implemented accessor of the classes in
   [decls]. *)
let generate decls =
  List.iter decls ~f:(function
    | StructDef s ->
        List.iter s.decls ~f:(function
          | Property p -> List.iter p.accessors ~f:(generate_accessor p)
          | _ -> ())
    | _ -> ())
