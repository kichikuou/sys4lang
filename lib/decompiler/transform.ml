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

open Base
open Ast
open Loc

type ast_transform = statement loc -> statement loc

(* Rewrites
      if (cond) { /*empty*/ } else {
        <else-body>
      }
   to
      if (cond)
        goto label;
      <else-body>
      label:
   if <else-body> contains declarations for variables used in the rest of the function. *)
let expand_else_scope stmt =
  let live_vars = ref Set.Poly.empty in
  let process_expr =
    walk_expr ~lvalue_cb:(function
      | Var (LocalPage, v) -> live_vars := Set.Poly.add !live_vars v
      | _ -> ())
  in
  let process_expr_opt = Option.iter ~f:process_expr in
  let rec process_stmt stmt =
    let return txt = [ { stmt with txt } ] in
    match stmt.txt with
    | VarDecl (_, None) -> [ stmt ]
    | VarDecl (_, Some (_, e)) ->
        process_expr e;
        [ stmt ]
    | Expression e ->
        process_expr e;
        [ stmt ]
    | Label _ -> [ stmt ]
    | IfElse (e, ({ txt = Block []; _ } as stmt1), stmt2) -> (
        let live_vars_after_else = !live_vars in
        let has_decls_for_live_vars { txt; _ } =
          match txt with
          | VarDecl (v, _) ->
              if Set.Poly.mem live_vars_after_else v then true else false
          | _ -> false
        in
        match rec_stmt stmt2 with
        | { txt = Block stmts; _ } as stmt2
          when List.exists stmts ~f:has_decls_for_live_vars ->
            let goto_stmt = { stmt1 with txt = Goto (stmt2.end_addr, -1) } in
            let else_block = { stmt1 with txt = Block [] } in
            let label =
              {
                txt = Label (Address stmt2.end_addr);
                addr = stmt2.end_addr;
                end_addr = stmt2.end_addr;
              }
            in
            let if_stmt =
              { stmt with txt = IfElse (e, goto_stmt, else_block) }
            in
            (label :: stmts) @ [ if_stmt ]
        | _ -> return (IfElse (e, stmt1, stmt2)))
    | IfElse (e, stmt1, stmt2) ->
        let stmt1 = rec_stmt stmt1 in
        let stmt2 = rec_stmt stmt2 in
        return @@ IfElse (e, stmt1, stmt2)
    | While (cond, body) ->
        let body = rec_stmt body in
        process_expr cond;
        return @@ While (cond, body)
    | DoWhile (body, cond) ->
        process_expr cond.txt;
        let body = rec_stmt body in
        return @@ DoWhile (body, cond)
    | For (init, cond, inc, body) ->
        let init = Option.map ~f:rec_stmt init in
        let body = rec_stmt body in
        process_expr_opt cond;
        process_expr_opt inc;
        return @@ For (init, cond, inc, body)
    | ForEach r ->
        let body = rec_stmt r.body in
        process_expr r.array;
        return @@ ForEach { r with body }
    | Break -> [ stmt ]
    | Continue -> [ stmt ]
    | Goto _ -> [ stmt ]
    | Return e ->
        process_expr_opt e;
        [ stmt ]
    | ScenarioJump _ -> [ stmt ]
    | Msg (_, e) ->
        process_expr_opt e;
        [ stmt ]
    | Assert e ->
        process_expr e;
        [ stmt ]
    | Block stmts ->
        return @@ Block (List.concat (List.map stmts ~f:process_stmt))
        (* reversed order *)
    | Switch (id, e, stmt) ->
        let stmt = rec_stmt stmt in
        process_expr e;
        return @@ Switch (id, e, stmt)
  and rec_stmt stmt = make_block (process_stmt stmt) in
  if Ain.ain.ifthen_optimized then rec_stmt stmt else stmt

let rename_labels stmt =
  let targets = ref [] in
  walk_statement stmt ~f:(function
    | Goto (addr, _) when not (List.mem !targets addr ~equal:( = )) ->
        targets := addr :: !targets
    | _ -> ());
  let targets =
    List.rev !targets
    |> List.mapi ~f:(fun i addr -> (addr, i))
    |> Hashtbl.of_alist_exn (module Int)
  in
  let last_label_addr = ref (-1) in
  let rec update stmt =
    let txt =
      match stmt.txt with
      | Label (Address addr) -> (
          match Hashtbl.find targets addr with
          | Some i when addr <> !last_label_addr ->
              last_label_addr := addr;
              Label (Address i)
          | _ -> Block [] (* remove unused or duplicate labels *))
      | IfElse (e, stmt1, stmt2) -> IfElse (e, update stmt1, update stmt2)
      | While (cond, body) -> While (cond, update body)
      | DoWhile (body, cond) -> DoWhile (update body, cond)
      | For (init, cond, inc, body) -> For (init, cond, inc, update body)
      | Block stmts ->
          (List.map stmts ~f:update
          |> List.filter ~f:(function
            | { txt = Block []; _ } -> false
            | _ -> true)
          |> make_block)
            .txt
      | Switch (id, e, stmt) -> Switch (id, e, update stmt)
      | Goto (addr, x) -> Goto (Hashtbl.find_exn targets addr, x)
      | stmt -> stmt
    in
    { stmt with txt }
  in
  update stmt

let recover_loop_initializer stmt =
  let rec reduce left = function
    | [] -> left
    | s1 :: ({ txt = For (None, None, None, _); _ } as s2) :: right ->
        (* Do not transform loops where both cond and inc are empty. *)
        reduce (s2 :: s1 :: left) right
    | ({ txt = Expression (AssignOp _) | VarDecl (_, Some _); addr; _ } as init)
      :: { txt = For (None, cond, inc, body); end_addr; _ }
      :: right ->
        (* Move the preceding assignment or declaration into the for-init clause. *)
        reduce
          ({ txt = For (Some init, cond, inc, body); addr; end_addr } :: left)
          right
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let remove_redundant_return stmt =
  {
    stmt with
    txt =
      (match stmt.txt with
      | Return None -> Block []
      | Block ({ txt = Return None; _ } :: stmts) -> Block stmts
      | Block ({ txt = Return _; _ } :: ({ txt = Return _; _ } :: _ as stmts))
        ->
          Block stmts
      | stmt -> stmt);
  }

let remove_implicit_array_free stmt =
  let process_block stmts =
    let vars =
      List.rev_filter_map stmts ~f:(function
        | { txt = VarDecl (({ type_ = Array _; _ } as var), _); _ } -> Some var
        | _ -> None)
    in
    let remove_free vars stmts =
      List.drop_while stmts ~f:(function
        | {
            txt =
              Expression
                ( Call (Builtin (A_FREE, Var (LocalPage, v)), [])
                | Call
                    ( HllFunc ("Array", { name = "Free"; _ }),
                      [ Load (Var (_, v)) ] ) );
            _;
          } ->
            List.exists vars ~f:(fun var -> phys_equal var v)
        | _ -> false)
    in
    let rec walk vars stmts =
      match stmts with
      | [] -> []
      | ({ txt = Goto _ | Break | Continue; _ } as stmt) :: stmts ->
          stmt :: walk vars (remove_free vars stmts)
      | ({ txt = IfElse (e, stmt1, stmt2); _ } as stmt) :: stmts ->
          {
            stmt with
            txt = IfElse (e, walk_stmt vars stmt1, walk_stmt vars stmt2);
          }
          :: walk vars stmts
      | stmt :: stmts -> stmt :: walk vars stmts
    and walk_stmt vars = function
      | { txt = Block stmts; _ } as stmt ->
          { stmt with txt = Block (walk vars stmts) }
      | { txt = IfElse (e, stmt1, stmt2); _ } as stmt ->
          {
            stmt with
            txt = IfElse (e, walk_stmt vars stmt1, walk_stmt vars stmt2);
          }
      | stmt -> stmt
    in
    if List.is_empty vars then stmts else walk vars (remove_free vars stmts)
  in
  match stmt with
  | { txt = Block stmts; _ } ->
      { stmt with txt = Block (List.map stmts ~f:(map_block ~f:process_block)) }
  | stmt -> map_block stmt ~f:process_block

(* Some functions in Rance 6 and Tsuma Shibori have Array.free for out-of-scope
   variables. This transform removes them. *)
let remove_array_free_for_dead_arrays stmt =
  let dead_arrays = ref [] in
  let process_block stmts =
    let arrays =
      List.filter_map stmts ~f:(function
        | { txt = VarDecl (({ type_ = Array _; _ } as var), _); _ } -> Some var
        | _ -> None)
    in
    let rec remove_free = function
      | {
          txt = Expression (Call (Builtin (A_FREE, Var (LocalPage, v)), []));
          _;
        }
        :: stmts
        when List.exists !dead_arrays ~f:(fun var -> phys_equal var v) ->
          Stdio.eprintf
            "Warning: Removing Array.free for out-of-scope variable %s\n" v.name;
          remove_free stmts
      | ({ txt = Break | Goto _; _ } as stmt) :: stmts ->
          stmt :: remove_free stmts
      | stmts -> stmts
    in
    let stmts = remove_free stmts in
    dead_arrays := List.append arrays !dead_arrays;
    stmts
  in
  map_block stmt ~f:process_block

(* Removes Array.Free() for temporary arrays for array literals. *)
let remove_array_free_for_temporary_arrays stmt =
  if Ain.ain.vers < 12 then stmt
  else
    let process_block =
      List.filter ~f:(function
        | {
            txt =
              Expression
                (Call
                   ( HllFunc ("Array", { name = "Free"; _ }),
                     [ Load (Var (_, v)) ] ));
            _;
          } ->
            not (String.is_prefix v.name ~prefix:"<dummy : new array")
        | _ -> true)
    in
    map_block stmt ~f:process_block

let remove_generated_initializer_call = function
  | { txt = Block stmts; _ } as stmt -> (
      (* The `<struct>@2();` call is the first statement of the constructor, but
         in ain v0/v1 local variable declarations are hoisted ahead of it, so
         skip any leading declarations before looking for the call. *)
      let decls, rest =
        List.split_while (List.rev stmts) ~f:(fun s ->
            match s.txt with VarDecl _ -> true | _ -> false)
      in
      match rest with
      | { txt = Expression (Call (Method (Page StructPage, f), [])); _ } :: rest
        when String.is_suffix f.name ~suffix:"@2" ->
          { stmt with txt = Block (List.rev (decls @ rest)) }
      | _ -> stmt)
  | stmt -> stmt

let remove_dummy_variable_assignment stmt =
  let strip_dummy_assignment = function
    | AssignOp (_, Var (LocalPage, v), expr) when Ain.Variable.is_dummy v ->
        expr
    | expr -> expr
  in
  map_expr ~f:strip_dummy_assignment stmt
  |> map_stmt ~f:(function
    | VarDecl (v, Some (_, e)) when Ain.Variable.is_dummy v -> Expression e
    | stmt -> stmt)

let remove_generated_lockpeek stmt =
  let rec reduce left = function
    | [] -> left
    | ({ txt = Expression (Call (SysCall 4, [])); _ } as unlockpeek) :: right
      -> (
        match left with
        | (( { txt = VarDecl ({ type_ = Ref _; _ }, Some _); _ }
           | { txt = Expression (AssignOp (PSEUDO_REF_ASSIGN, _, _)); _ } ) as
           stmt)
          :: { txt = Expression (Call (SysCall 3, [])); _ }
          :: left ->
            reduce (stmt :: left) right
        | { txt = Expression (Call (SysCall 3, [])); _ } :: left ->
            reduce left right
        | _ -> reduce (unlockpeek :: left) right)
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let remove_vardecl_default_rhs stmt =
  map_stmt stmt ~f:(function
    | VarDecl
        ( v,
          Some (_, (Null | RefTo NullPlace | Number 0l | Float 0.0 | String ""))
        ) ->
        VarDecl (v, None)
    (* A bool variable without an initializer is initialized with 0. *)
    | VarDecl (v, Some (_, Boolean false)) when Ain.ain.vers >= 12 ->
        VarDecl (v, None)
    | s -> s)

let fold_newline_func_to_msg stmt =
  let rec reduce left = function
    | [] -> left
    | { txt = Msg (m, None); addr; _ }
      :: { txt = Expression (Call _ as e); end_addr; _ }
      :: right ->
        reduce ({ txt = Msg (m, Some e); addr; end_addr } :: left) right
    | stmt :: right -> reduce (stmt :: left) right
  in
  map_block stmt ~f:(fun stmts -> reduce [] (List.rev stmts))

let is_default_arg (param : Ain.Variable.t) arg =
  match (param.init_val, arg) with
  | Some (Ain.Variable.Int n), (Number m | EnumValue (_, m)) -> Int32.equal n m
  | Some (Ain.Variable.Int n), Boolean b -> Int32.equal n (if b then 1l else 0l)
  | Some (Ain.Variable.Float f), Float f' ->
      Int64.equal (Int64.bits_of_float f) (Int64.bits_of_float f')
  | Some (Ain.Variable.String s), String s' -> String.equal s s'
  | ( Some Ain.Variable.Void,
      (Null | RefTo NullPlace | BoundMethod (Number -1l, { name = "NULL"; _ }))
    ) ->
      true
  | _ -> false

let omit_default_args (func : Ain.Function.t) args =
  let params =
    List.filter (Ain.Function.args func) ~f:(fun v ->
        match v.type_ with Type.Void -> false | _ -> true)
  in
  match
    List.map2 args params ~f:(fun arg param ->
        if is_default_arg param arg then OmittedArg else arg)
  with
  | Unequal_lengths -> args
  | Ok args ->
      List.rev
        (List.drop_while (List.rev args) ~f:(function
          | OmittedArg -> true
          | _ -> false))

let implements_interface (func : Ain.Function.t) =
  match (Ain.Function.parse_name func).struct_name with
  | None -> false
  | Some name -> (
      match Hashtbl.find Ain.ain.struct_by_name name with
      | Some struc -> not (Array.is_empty struc.interfaces)
      | None -> false)

let remove_optional_arguments =
  map_expr ~f:(function
    | Call ((Function func as f), args) -> Call (f, omit_default_args func args)
    (* sys4c resolves a call through an interface to the method declaration of
       the interface, which has no default arguments. *)
    | Call ((Method (_, func) as f), args) when not (implements_interface func)
      ->
        Call (f, omit_default_args func args)
    | Call ((Builtin (PSEUDO_A_NUMOF1, _) as f), [ Number 1l ]) -> Call (f, [])
    | Call
        ( (Builtin (A_SORT, _) as f),
          [ (Null | BoundMethod (Number -1l, { name = "NULL"; _ })) ] ) ->
        Call (f, [])
    | Call
        ( (Builtin (A_FIND, _) as f),
          [ a; b; c; (Null | BoundMethod (Number -1l, { name = "NULL"; _ })) ]
        ) ->
        Call (f, [ a; b; c ])
    | Call ((Builtin2 (FTOS, _) as f), [ Number -1l ]) -> Call (f, [])
    | expr -> expr)

(** Rewrites
    {[
      ref array@T dummy2 = array_expr;
      int dummy1 = -1;
      while (++dummy1 < Array.Numof(dummy2)) {
        ref T var = dummy2[dummy1];
        body;
      }
    ]}
    to
    {[
      foreach (var : array_expr) { body }
    ]}

    and
    {[
      ref array@T dummy2 = array_expr;
      int dummy1 = Array.Numof(dummy2);
      while (--dummy1 >= 0) {
        ref T var = dummy2[dummy1];
        body;
      }
    ]}
    to
    {[
      foreach_r (var : array_expr) { body }
    ]} *)
let recognize_foreach stmt =
  let maybe_match_foreach i_assign arr_assign while_stmt =
    match (i_assign, arr_assign, while_stmt) with
    | ( { txt = VarDecl (arr_dummy, Some (ASSIGN, array_expr)); _ },
        { txt = VarDecl (i_var, Some (ASSIGN, i_init)); _ },
        { txt = While (while_cond, while_body); addr; end_addr } ) -> (
        match (i_init, while_cond) with
        | ( Number -1l,
            BinaryOp
              ( LT,
                Load (IncDec (Prefix, Increment, Var (LocalPage, i_var'))),
                Call
                  ( HllFunc ("Array", { name = "Numof"; _ }),
                    [ Load (Var (LocalPage, arr_var)) ] ) ) )
        | ( Call
              ( HllFunc ("Array", { name = "Numof"; _ }),
                [ Load (Var (LocalPage, arr_var)) ] ),
            BinaryOp
              ( GTE,
                Load (IncDec (Prefix, Decrement, Var (LocalPage, i_var'))),
                Number 0l ) )
          when phys_equal i_var i_var'
               && phys_equal arr_dummy arr_var
               && Ain.Variable.is_dummy arr_dummy -> (
            let body_stmts =
              match while_body.txt with
              | Block stmts -> stmts
              | s -> [ { while_body with txt = s } ]
            in
            match List.rev body_stmts with
            | {
                txt =
                  VarDecl
                    ( loop_var,
                      Some
                        ( R_ASSIGN,
                          RefTo
                            (Elem
                               ( Load (Var (LocalPage, arr_var'')),
                                 Load (Var (LocalPage, i_var'')) )) ) );
                _;
              }
              :: body_rest ->
                if phys_equal arr_var arr_var'' && phys_equal i_var i_var'' then
                  let new_body = make_block (List.rev body_rest) in
                  let foreach_stmt =
                    {
                      txt =
                        ForEach
                          {
                            rev = not Poly.(i_init = Number (-1l));
                            var = loop_var;
                            ivar =
                              (if Ain.Variable.is_dummy i_var then None
                               else Some i_var);
                            array = array_expr;
                            body = new_body;
                          };
                      addr;
                      end_addr;
                    }
                  in
                  Some foreach_stmt
                else None
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec reduce acc stmts =
    match stmts with
    | s3 :: s2 :: s1 :: tail -> (
        match maybe_match_foreach s1 s2 s3 with
        | Some new_stmt -> reduce (new_stmt :: acc) tail
        | None -> reduce (s3 :: acc) (s2 :: s1 :: tail))
    | s :: tail -> reduce (s :: acc) tail
    | [] -> List.rev acc
  in
  map_block stmt ~f:(fun stmts -> reduce [] stmts)

(* True if [e] is an interface. The code of a comparison of an interface with
   NULL can have a NOT that the source does not have. A comparison of
   references has a NOT only if the source has it: !(a === b) and a !== b are
   different code. *)
let rec is_interface_value = function
  | InterfaceCast _ -> true
  | Option e -> is_interface_value e
  | Call
      ( ( Function { return_type = Ref (IFace _); _ }
        | Method (_, { return_type = Ref (IFace _); _ }) ),
        _ )
  | AssignOp (_, Var (_, { type_ = Ref (IFace _); _ }), _)
  | Load
      ( Var (_, { type_ = Ref (IFace _); _ })
      | Member (_, { type_ = Ref (IFace _); _ }) ) ->
      true
  | _ -> false

let simplify_boolean_expr stmt =
  if Ain.ain.vers < 6 then stmt
  else
    map_expr stmt ~f:(function
      | UnaryOp (NOT, BinaryOp (GT, e1, e2)) -> BinaryOp (LTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (LT, e1, e2)) -> BinaryOp (GTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (GTE, e1, e2)) -> BinaryOp (LT, e1, e2)
      | UnaryOp (NOT, BinaryOp (LTE, e1, e2)) -> BinaryOp (GT, e1, e2)
      | UnaryOp (NOT, BinaryOp (EQUALE, e1, e2)) -> BinaryOp (NOTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (NOTE, e1, e2)) -> BinaryOp (EQUALE, e1, e2)
      | UnaryOp (NOT, BinaryOp (R_EQUALE, e1, e2))
        when is_interface_value e1 || is_interface_value e2 ->
          BinaryOp (R_NOTE, e1, e2)
      | UnaryOp (NOT, BinaryOp (R_NOTE, e1, e2))
        when is_interface_value e1 || is_interface_value e2 ->
          BinaryOp (R_EQUALE, e1, e2)
      | BinaryOp (NOTE, e, Boolean false) -> e
      | expr -> expr)

let strip_option = function Option obj -> obj | obj -> obj

let convert_ternary_op_to_null_coalescing stmt =
  if Ain.ain.vers < 11 then stmt
  else
    (* In AIN v12, obj === NULL ? b : a is a ?? b only when a is a chain of
       obj. *)
    let is_null_conditional obj e =
      Ain.ain.vers < 12 || is_chain_of (strip_option obj) e
    in
    map_expr stmt ~f:(function
      | TernaryOp
          ( UnaryOp
              (NOT, BinaryOp ((EQUALE | R_EQUALE), obj, (Null | Number -1l))),
            e1,
            e2 )
        when is_null_conditional obj e1 && contains_expr e1 (strip_option obj)
        ->
          BinaryOp
            (PSEUDO_NULL_COALESCE, insert_option e1 (strip_option obj), e2)
      | TernaryOp
          (BinaryOp ((EQUALE | R_EQUALE), obj, (Null | Number -1l)), e1, e2)
        when is_null_conditional obj e2 && contains_expr e2 (strip_option obj)
        ->
          BinaryOp
            (PSEUDO_NULL_COALESCE, insert_option e2 (strip_option obj), e1)
      | expr -> expr)

let contains_option expr =
  let exception Found in
  try
    walk_expr expr ~expr_cb:(function Option _ -> raise Found | _ -> ());
    false
  with Found -> true

let simplify_null_coalescing stmt =
  if Ain.ain.vers < 11 then stmt
  else
    map_expr stmt ~f:(function
      (* expr? ?? NULL | expr ?? NULL => expr *)
      | BinaryOp (PSEUDO_NULL_COALESCE, (Option e1 | e1), Null) -> e1
      (* The value of a failed cast is NULL: T(e) ?? NULL => T(e) *)
      | BinaryOp
          ( PSEUDO_NULL_COALESCE,
            (Option (InterfaceCast _ as e1) | (InterfaceCast _ as e1)),
            Number -1l ) ->
          e1
      (* expr1? ?? expr2 => expr1 ?? expr2 *)
      | BinaryOp (PSEUDO_NULL_COALESCE, Option e1, e2) ->
          BinaryOp (PSEUDO_NULL_COALESCE, e1, e2)
      (* Same, with the option marker inside the deref of a nullable *)
      | BinaryOp (PSEUDO_NULL_COALESCE, Load (Pointee (Option e1)), e2) ->
          BinaryOp (PSEUDO_NULL_COALESCE, Load (Pointee e1), e2)
      (* An option<T> value that is converted to a reference: a reference to
         a temporary variable that holds the value, or NULL. *)
      | BinaryOp
          ( PSEUDO_NULL_COALESCE,
            RefTo (Pointee (TempRef (_, Option e1))),
            RefTo NullPlace ) ->
          e1
      (* Same, with another value for the null path *)
      | BinaryOp
          (PSEUDO_NULL_COALESCE, RefTo (Pointee (TempRef (_, Option e1))), e2)
        ->
          BinaryOp (PSEUDO_NULL_COALESCE, e1, e2)
      (* A null-conditional chain whose value is a reference to a scalar:
         x?.m ?? NULL => x?.m *)
      | BinaryOp (PSEUDO_NULL_COALESCE, (RefTo _ as e1), RefTo NullPlace)
        when contains_option e1 ->
          e1
      | expr -> expr)

(* a?.m = v as a statement is (a?.m = v) ?? v. The null path has the value of
   the assignment. *)
let recover_null_conditional_assignment stmt =
  if Ain.ain.vers < 11 then stmt
  else
    (* The value of the null path is converted to the type of the member. *)
    let rec strip = function
      | Copy e | UnaryOp ((ITOF | FTOI), e) -> strip e
      | e -> e
    in
    map_stmt stmt ~f:(function
      | Expression
          (BinaryOp
             ( PSEUDO_NULL_COALESCE,
               ((AssignOp (_, _, rhs) | PropertySet { rhs; _ }) as e),
               v ))
        when Poly.equal (strip rhs) (strip v) ->
          Expression e
      | stmt -> stmt)

(* Rewrites if ((x <- T(e)) !== NULL) to if (e is T x), and
   if ((x <- T(e)) === NULL) S to if (!(e is T x)) S, when the cast is the
   first appearance of x. The second form must be a statement of a block and
   have no else clause; otherwise the declaration of x with the initializer
   T(e) precedes if (x === NULL). A later declaration of x becomes an
   assignment. *)
let recover_condition_declarations stmt =
  if Ain.ain.vers < 12 then stmt
  else
    let cast_condition = function
      | BinaryOp
          ( ((R_EQUALE | R_NOTE) as op),
            AssignOp
              (PSEUDO_REF_ASSIGN, Var (LocalPage, v), (InterfaceCast _ as cast)),
            (Null | Number -1l) ) ->
          Some (Poly.equal op Instructions.R_NOTE, v, cast)
      | _ -> None
    in
    let seen = ref [] and targets = ref [] in
    let visit v ~is_target =
      if not (Stdlib.List.memq v !seen) then (
        seen := v :: !seen;
        if is_target then targets := v :: !targets)
    in
    walk_statement stmt ~f:(function
      | VarDecl (v, _) -> visit v ~is_target:false
      | IfElse (e, _, _) ->
          Option.iter (cast_condition e) ~f:(fun (_, v, _) ->
              visit v ~is_target:true)
      | _ -> ());
    let is_target v = Stdlib.List.memq v !targets in
    (* The statements that replace [s] in a block, in reversed order. *)
    let expand (s : statement loc) =
      match s.txt with
      | IfElse (e, s1, s2) -> (
          match cast_condition e with
          | Some (false, v, cast) when is_target v -> (
              match s2.txt with
              | Block [] ->
                  [
                    {
                      s with
                      txt = IfElse (UnaryOp (NOT, CondDecl (v, cast)), s1, s2);
                    };
                  ]
              | _ ->
                  let test =
                    BinaryOp (R_EQUALE, Load (Var (LocalPage, v)), Null)
                  in
                  [
                    { s with txt = IfElse (test, s1, s2) };
                    {
                      txt = VarDecl (v, Some (ASSIGN, cast));
                      addr = s.addr;
                      end_addr = s.addr;
                    };
                  ])
          | _ -> [ s ])
      | _ -> [ s ]
    in
    map_stmt stmt ~f:(function
      | Block stmts -> Block (List.concat_map stmts ~f:expand)
      | IfElse (e, s1, s2) as stmt -> (
          match cast_condition e with
          | Some (true, v, cast) when is_target v ->
              IfElse (CondDecl (v, cast), s1, s2)
          | _ -> stmt)
      | VarDecl (v, init) when is_target v ->
          let rhs = Option.value_map init ~default:Null ~f:snd in
          Expression (AssignOp (PSEUDO_REF_ASSIGN, Var (LocalPage, v), rhs))
      | stmt -> stmt)

(* The expressions of a statement, except the expressions of its child
   statements. *)
let own_expressions = function
  | VarDecl (_, Some (_, e))
  | Expression e
  | IfElse (e, _, _)
  | While (e, _)
  | DoWhile (_, { txt = e; _ })
  | Switch (_, e, _)
  | Return (Some e)
  | Msg (_, Some e)
  | Assert e ->
      [ e ]
  | For (_, cond, inc, _) -> List.filter_opt [ cond; inc ]
  | ForEach { array; _ } -> [ array ]
  | VarDecl (_, None)
  | Label _ | Block _ | Break | Continue | Goto _
  | Return None
  | ScenarioJump _
  | Msg (_, None) ->
      []

(* The child statements of a statement, in the order of the source. *)
let children = function
  | Block stmts -> List.rev stmts
  | IfElse (_, s1, s2) -> [ s1; s2 ]
  | While (_, s) | DoWhile (s, _) | Switch (_, _, s) | ForEach { body = s; _ }
    ->
      [ s ]
  | For (init, _, _, body) -> Option.to_list init @ [ body ]
  | VarDecl _ | Expression _ | Label _ | Break | Continue | Goto _ | Return _
  | ScenarioJump _ | Msg _ | Assert _ ->
      []

(* A reference variable has no code for its declaration, so the decompiler
   declares it at its first assignment. When the variable is used outside the
   scope of that statement, the declaration moves to the innermost block that
   contains all the uses, before the first statement of the block that uses
   the variable. The first assignment becomes v <- e. *)
let hoist_ref_var_decls stmt =
  (* A path is the list of the statements from the root to a statement. *)
  let decls = ref [] and uses = ref [] in
  let rec visit path (s : statement loc) =
    let path = path @ [ s ] in
    (match s.txt with
    | VarDecl (({ type_ = Ref _; _ } as v), _) ->
        decls := (v, s, path) :: !decls
    | _ -> ());
    List.iter (own_expressions s.txt)
      ~f:
        (walk_expr ~lvalue_cb:(function
          | Var (LocalPage, v) -> uses := (v, path) :: !uses
          | _ -> ()));
    List.iter (children s.txt) ~f:(visit path)
  in
  visit [] stmt;
  let rec common_prefix a b =
    match (a, b) with
    | x :: a, y :: b when phys_equal x y -> x :: common_prefix a b
    | _ -> []
  in
  let is_block (s : statement loc) =
    match s.txt with Block _ -> true | _ -> false
  in
  (* (variable, declaration, the child of the block before which the variable
     is declared) *)
  let moves =
    List.filter_map !decls ~f:(fun (v, decl, decl_path) ->
        if List.count !decls ~f:(fun (v', _, _) -> phys_equal v v') > 1 then
          None
        else
          let paths =
            decl_path
            :: List.filter_map !uses ~f:(fun (v', path) ->
                Option.some_if (phys_equal v v') path)
          in
          let common = List.reduce_exn paths ~f:common_prefix in
          (* The scope of the declaration. The scope of the init clause of a
             for-statement is the scope of the for-statement. *)
          let scope =
            match List.rev decl_path with
            | _
              :: ({ txt = For (Some init, _, _, _); _ } as _for)
              :: parent :: _
              when phys_equal init decl ->
                Some parent
            | _ :: parent :: _ -> Some parent
            | _ -> None
          in
          match scope with
          | Some scope when List.mem common scope ~equal:phys_equal -> None
          | _ -> (
              match List.last (List.filter common ~f:is_block) with
              | None -> None
              | Some block ->
                  let depth =
                    fst
                      (Option.value_exn
                         (List.findi common ~f:(fun _ s -> phys_equal s block)))
                  in
                  let child =
                    List.find_exn (children block.txt) ~f:(fun c ->
                        List.exists paths ~f:(fun path ->
                            match List.nth path (depth + 1) with
                            | Some s -> phys_equal s c
                            | None -> false))
                  in
                  Some (v, decl, child)))
  in
  if List.is_empty moves then stmt
  else
    let rec rebuild (s : statement loc) =
      let txt =
        match s.txt with
        | VarDecl (v, init)
          when List.exists moves ~f:(fun (_, decl, _) -> phys_equal decl s) ->
            Option.value_map init ~default:(Block []) ~f:(fun (_, e) ->
                Expression (AssignOp (PSEUDO_REF_ASSIGN, Var (LocalPage, v), e)))
        | Block stmts ->
            (* in reversed order *)
            Block
              (List.concat_map stmts ~f:(fun c ->
                   let c' = rebuild c in
                   let c' =
                     match c'.txt with
                     | Block [] when not (Poly.equal c.txt (Block [])) -> []
                     | _ -> [ c' ]
                   in
                   c'
                   @ List.filter_map moves ~f:(fun (v, _, child) ->
                       Option.some_if (phys_equal child c)
                         {
                           txt = VarDecl (v, None);
                           addr = c.addr;
                           end_addr = c.addr;
                         })))
        | IfElse (e, s1, s2) -> IfElse (e, rebuild s1, rebuild s2)
        | While (e, s) -> While (e, rebuild s)
        | DoWhile (s, e) -> DoWhile (rebuild s, e)
        | Switch (id, e, s) -> Switch (id, e, rebuild s)
        | For (init, cond, inc, body) ->
            For (Option.map init ~f:rebuild, cond, inc, rebuild body)
        | ForEach r -> ForEach { r with body = rebuild r.body }
        | txt -> txt
      in
      { s with txt }
    in
    rebuild stmt

(* Collects local variable deletion instructions from a function's raw bytecode.
   Returns:
   - [delete_next]: maps start addr -> end addr for every local delete sequence
     (including dummy variables and temporary array frees), so we can test
     whether only deletion instructions exist between two addresses.
   - [user_deletes]: list of (addr, var) for non-dummy local variables. *)
let collect_local_deletes (f : CodeSection.function_t) =
  let delete_next = Hashtbl.create (module Int) in
  let user_deletes = ref [] in
  let vars = f.func.vars in
  let nr_vars = Array.length vars in
  let record_delete ~addr ~end_addr var =
    Hashtbl.set delete_next ~key:addr ~data:end_addr;
    if not (Ain.Variable.is_dummy var) then
      user_deletes := (addr, var) :: !user_deletes
  in
  let open Instructions in
  let rec scan = function
    | [] -> ()
    | { txt = PUSHLOCALPAGE; addr; _ }
      :: { txt = PUSH n; _ }
      :: { txt = DUP2; _ }
      :: { txt = REF; _ }
      :: { txt = DELETE; _ }
      :: { txt = PUSH -1l; _ }
      :: { txt = ASSIGN; _ }
      :: { txt = POP; end_addr; _ }
      :: rest
      when Ain.ain.vers >= 12 ->
        let idx = Int32.to_int_exn n in
        (if idx >= 0 && idx < nr_vars then
           let var = vars.(idx) in
           match var.type_ with
           | Struct _ | Ref _ -> record_delete ~addr ~end_addr var
           | _ -> ());
        scan rest
    | { txt = PUSHLOCALPAGE; addr; _ }
      :: { txt = PUSH n; _ }
      :: { txt = REF; _ }
      :: { txt = CALLHLL (lib_id, func_id, _); end_addr; _ }
      :: rest
      when Ain.ain.vers >= 12 ->
        let idx = Int32.to_int_exn n in
        (if idx >= 0 && idx < nr_vars then
           let var = vars.(idx) in
           let lib = Ain.ain.hll0.(lib_id) in
           let hll_func = lib.functions.(func_id) in
           if
             String.(lib.name = "Array" && hll_func.name = "Free")
             && String.is_prefix var.name ~prefix:"<dummy : new array"
           then Hashtbl.set delete_next ~key:addr ~data:end_addr);
        scan rest
    | { txt = SH_LOCALDELETE n; _ }
      :: ({ txt = SH_LOCALCREATE (n', _); _ } :: _ as rest)
      when n = n' ->
        (* Struct variable declaration: SH_LOCALDELETE immediately followed by
           SH_LOCALCREATE is initialization, not scope-end deletion. *)
        scan rest
    | { txt = SH_LOCALDELETE n; addr; end_addr } :: rest ->
        if n >= 0 && n < nr_vars then record_delete ~addr ~end_addr vars.(n);
        scan rest
    | _ :: rest -> scan rest
  in
  scan f.code;
  (delete_next, List.rev !user_deletes)

(* Recovers nested `{ ... }` blocks from scope-end local variable deletions
   (.LOCALDELETE in v12, SH_LOCALDELETE in v4-v11). *)
let recover_nested_blocks (f : CodeSection.function_t) stmt =
  if Ain.ain.vers <= 1 then stmt
  else
    let delete_next, user_deletes = collect_local_deletes f in
    if List.is_empty user_deletes then stmt
    else
      let rec only_deletes_between from_addr to_addr =
        if from_addr = to_addr then true
        else if from_addr < 0 || from_addr > to_addr then false
        else
          match Hashtbl.find delete_next from_addr with
          | Some next_addr when next_addr > from_addr ->
              only_deletes_between next_addr to_addr
          | _ -> false
      in
      let declared_var_of_stmt (s : statement loc) =
        match s.txt with
        | VarDecl (v, _) -> Some v
        | For (Some { txt = VarDecl (v, _); _ }, _, _, _) -> Some v
        | IfElse (UnaryOp (NOT, CondDecl (v, _)), _, { txt = Block []; _ }) ->
            Some v
        | _ -> None
      in
      let array_free_var (s : statement loc) =
        match s.txt with
        | Expression
            ( Call (Builtin (A_FREE, Var (LocalPage, v)), [])
            | Call
                (HllFunc ("Array", { name = "Free"; _ }), [ Load (Var (_, v)) ])
              ) ->
            Some v
        | _ -> None
      in
      let stmt_uses_var (s : statement loc) (v : Ain.Variable.t) =
        let used = ref false in
        walk s ~lvalue_cb:(function
          | Var (LocalPage, v') when phys_equal v v' -> used := true
          | _ -> ());
        !used
      in
      let used_after (arr : statement loc array) idx v =
        let n = Array.length arr in
        let rec loop i =
          if i >= n then false
          else if stmt_uses_var arr.(i) v then true
          else loop (i + 1)
        in
        loop (idx + 1)
      in
      let stmt_gotos (s : statement loc) =
        let acc = ref [] in
        walk_statement s ~f:(function
          | Goto (lbl, _) -> acc := lbl :: !acc
          | _ -> ());
        !acc
      in
      let has_label_after (arr : statement loc array) start_idx target =
        let n = Array.length arr in
        let rec loop i =
          if i >= n then false
          else
            match arr.(i).txt with
            | Label (Address lbl) when lbl = target -> true
            | _ -> loop (i + 1)
        in
        loop start_idx
      in
      let process_block ~is_top_level (stmts_rev : statement loc list) =
        let arr = Array.of_list (List.rev stmts_rev) in
        let n = Array.length arr in
        if n = 0 then stmts_rev
        else
          let decls =
            Array.filter_mapi arr ~f:(fun i s ->
                Option.map (declared_var_of_stmt s) ~f:(fun v -> (i, v)))
          in
          let find_decl_idx v =
            Array.find_map decls ~f:(fun (i, v') ->
                Option.some_if (phys_equal v v') i)
          in
          let find_delete_boundary d v del_addr =
            if arr.(d).end_addr < 0 || del_addr < arr.(d).end_addr then None
            else
              let rec search e =
                if e >= n then None
                else if e < n - 1 then
                  let s_e = arr.(e) in
                  let s_next = arr.(e + 1) in
                  let in_range =
                    s_e.end_addr >= 0 && del_addr >= s_e.end_addr
                    && (s_next.end_addr < 0 || del_addr < s_next.end_addr)
                  in
                  let at_boundary =
                    in_range
                    && (only_deletes_between s_e.end_addr del_addr
                       || s_next.addr >= 0 && del_addr >= s_next.addr
                          && only_deletes_between s_next.addr del_addr)
                  in
                  if at_boundary then
                    let is_scope_exit_jump =
                      match s_next.txt with
                      | Break | Continue -> true
                      | Goto (target, _) ->
                          not (has_label_after arr (e + 2) target)
                      | _ -> false
                    in
                    if is_scope_exit_jump || used_after arr e v then None
                    else Some e
                  else search (e + 1)
                else if is_top_level then
                  let s_e = arr.(e) in
                  if
                    s_e.end_addr >= 0 && del_addr >= s_e.end_addr
                    && only_deletes_between s_e.end_addr del_addr
                  then Some e
                  else None
                else None
              in
              search d
          in
          (* Group (decl_idx, end_idx) pairs by end_idx. *)
          let by_end = Hashtbl.create (module Int) in
          List.iter user_deletes ~f:(fun (del_addr, v) ->
              match find_decl_idx v with
              | None -> ()
              | Some d -> (
                  match find_delete_boundary d v del_addr with
                  | None -> ()
                  | Some e ->
                      Hashtbl.update by_end e ~f:(function
                        | None -> d
                        | Some prev_d -> Int.min prev_d d)));
          if Hashtbl.is_empty by_end then stmts_rev
          else
            (* Extend each candidate interval with immediately following
               Array.Free(a) for arrays declared in this block and dead after. *)
            let extend_with_array_frees (s, e) =
              let rec loop s e =
                if e + 1 >= n then (s, e)
                else
                  match array_free_var arr.(e + 1) with
                  | Some a -> (
                      match find_decl_idx a with
                      | Some d_a when d_a <= e && not (used_after arr (e + 1) a)
                        ->
                          loop (Int.min s d_a) (e + 1)
                      | _ -> (s, e))
                  | None -> (s, e)
              in
              loop s e
            in
            let is_scope_exit_jump_at idx =
              if idx >= n then false
              else
                match arr.(idx).txt with
                | Break | Continue -> true
                | Goto (target, _) -> not (has_label_after arr (idx + 1) target)
                | _ -> false
            in
            let is_valid_interval (s, e) =
              if (e = n - 1 && not is_top_level) || is_scope_exit_jump_at (e + 1)
              then false
              else
                (* Must not contain switch case/default labels, nor an address
                   label targeted by a goto outside [s, e]. *)
                let labels_ok =
                  let ok = ref true in
                  for i = s to e do
                    match arr.(i).txt with
                    | Label (CaseInt _ | CaseStr _ | Default _) -> ok := false
                    | Label (Address lbl) ->
                        for j = 0 to n - 1 do
                          if j < s || j > e then
                            if
                              List.mem (stmt_gotos arr.(j)) lbl ~equal:Int.equal
                            then ok := false
                        done
                    | _ -> ()
                  done;
                  !ok
                in
                (* No non-Ref variable declared directly inside [s, e] may be
                   used after e. (Ref variables used after e are hoisted by
                   hoist_ref_var_decls.) *)
                let vars_ok =
                  Array.for_all decls ~f:(fun (d, v) ->
                      if d < s || d > e then true
                      else
                        match v.type_ with
                        | Type.Ref _ -> true
                        | _ -> not (used_after arr e v))
                in
                labels_ok && vars_ok
            in
            let candidates =
              Hashtbl.to_alist by_end
              |> List.map ~f:(fun (e, s) -> extend_with_array_frees (s, e))
              |> List.filter ~f:is_valid_interval
              |> List.sort ~compare:(fun (s1, e1) (s2, e2) ->
                  match Int.compare (e1 - s1) (e2 - s2) with
                  | 0 -> Int.compare s1 s2
                  | c -> c)
            in
            let overlaps (s1, e1) (s2, e2) =
              (s1 < s2 && s2 <= e1 && e1 < e2)
              || (s2 < s1 && s1 <= e2 && e2 < e1)
            in
            let accepted =
              List.fold candidates ~init:[] ~f:(fun acc iv ->
                  if
                    List.exists acc ~f:(fun iv' ->
                        Poly.equal iv iv' || overlaps iv iv')
                  then acc
                  else iv :: acc)
            in
            if List.is_empty accepted then stmts_rev
            else
              let rec build_range lo hi intervals =
                (* Find outermost intervals within [lo, hi]. *)
                let inside =
                  List.filter intervals ~f:(fun (s, e) -> s >= lo && e <= hi)
                in
                let outermost =
                  List.filter inside ~f:(fun (s, e) ->
                      not
                        (List.exists inside ~f:(fun (s', e') ->
                             (s' < s && e' >= e) || (s' <= s && e' > e))))
                  |> List.sort ~compare:(fun (s1, _) (s2, _) ->
                      Int.compare s1 s2)
                in
                let rec emit i acc = function
                  | [] ->
                      if i > hi then acc else emit (i + 1) (arr.(i) :: acc) []
                  | ((s, e) as iv) :: rest ->
                      if i < s then emit (i + 1) (arr.(i) :: acc) (iv :: rest)
                      else
                        let strictly_inside =
                          List.filter inside ~f:(fun iv' ->
                              not (Poly.equal iv iv'))
                        in
                        let inner_rev = build_range s e strictly_inside in
                        let blk =
                          {
                            txt = Block inner_rev;
                            addr = arr.(s).addr;
                            end_addr = arr.(e).end_addr;
                          }
                        in
                        emit (e + 1) (blk :: acc) rest
                in
                emit lo [] outermost
              in
              build_range 0 (n - 1) accepted
      in
      let rec walk_stmt ~is_top_level (s : statement loc) =
        let txt =
          match s.txt with
          | Block stmts ->
              let stmts =
                List.rev_map (List.rev stmts) ~f:(walk_stmt ~is_top_level:false)
              in
              Block (process_block ~is_top_level stmts)
          | IfElse (e, s1, s2) ->
              IfElse
                ( e,
                  walk_stmt ~is_top_level:false s1,
                  walk_stmt ~is_top_level:false s2 )
          | While (e, body) -> While (e, walk_stmt ~is_top_level:false body)
          | DoWhile (body, e) -> DoWhile (walk_stmt ~is_top_level:false body, e)
          | For (init, cond, inc, body) ->
              For (init, cond, inc, walk_stmt ~is_top_level:false body)
          | ForEach r ->
              ForEach { r with body = walk_stmt ~is_top_level:false r.body }
          | Switch (id, e, body) ->
              Switch (id, e, walk_stmt ~is_top_level:false body)
          | txt -> txt
        in
        { s with txt }
      in
      walk_stmt ~is_top_level:true stmt

let apply_all_transforms func stmt =
  stmt |> convert_ternary_op_to_null_coalescing |> simplify_null_coalescing
  |> recover_null_conditional_assignment |> expand_else_scope |> rename_labels
  |> recover_loop_initializer |> recognize_foreach
  |> remove_array_free_for_temporary_arrays |> remove_generated_lockpeek
  |> remove_dummy_variable_assignment |> remove_vardecl_default_rhs
  |> fold_newline_func_to_msg |> remove_optional_arguments
  |> simplify_boolean_expr |> recover_condition_declarations
  |> recover_nested_blocks func |> remove_implicit_array_free
  |> remove_array_free_for_dead_arrays |> remove_redundant_return
  |> hoist_ref_var_decls
