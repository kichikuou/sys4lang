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
open Loc
open Type
open Ast

let auto_deref = function Ref t -> t | t -> t

let array_element_type = function
  | Array element_type -> element_type
  | _ -> failwith "array_element_type: non-array type"

let builtin_type receiver_type insn args =
  let array_callback_type () =
    if Ain.ain.vers < 8 then FuncType (TypeVar.create Var)
    else Delegate (TypeVar.create Var)
  in
  let open Instructions in
  match insn with
  | A_NUMOF ->
      if snd (array_base_and_rank receiver_type) = 1 then
        (PSEUDO_A_NUMOF1, Int, [ Int ])
      else (A_NUMOF, Int, [ Int ])
  | A_EMPTY -> (insn, Bool, [])
  | A_ALLOC -> (insn, Void, List.map args ~f:(fun _ -> Int))
  | A_REALLOC -> (insn, Void, [ Int ])
  | A_FREE -> (insn, Void, [])
  | A_PUSHBACK -> (insn, Void, [ array_element_type receiver_type ])
  | A_POPBACK -> (insn, Void, [])
  | A_INSERT -> (insn, Void, [ Int; array_element_type receiver_type ])
  | A_ERASE -> (insn, Int, [ Int ])
  | A_FILL -> (insn, Int, [ Int; Int; array_element_type receiver_type ])
  | A_COPY -> (insn, Int, [ Int; Ref receiver_type; Int; Int ])
  | A_FIND ->
      ( insn,
        Int,
        [ Int; Int; array_element_type receiver_type; array_callback_type () ]
      )
  | A_SORT -> (insn, Void, [ array_callback_type () ])
  | A_SORT_MEM -> (
      match receiver_type with
      | Array (Struct n) -> (insn, Void, [ StructMember n ])
      | _ ->
          Printf.failwithf "A_SORT_MEM: unexpected receiver type %s"
            (show_ain_type receiver_type)
            ())
  | A_REVERSE -> (insn, Void, [])
  | S_EMPTY -> (insn, Bool, [])
  | S_LENGTH -> (insn, Int, [])
  | S_LENGTH2 -> (insn, Int, [])
  | S_LENGTHBYTE -> (insn, Int, [])
  | S_ERASE2 -> (insn, Void, [ Int ])
  | S_FIND -> (insn, Int, [ String ])
  | S_GETPART -> (insn, String, [ Int; Int ])
  | S_PUSHBACK2 -> (insn, Void, [ Char ])
  | S_POPBACK2 -> (insn, Void, [])
  | DG_NUMOF -> (insn, Int, [])
  | DG_CLEAR -> (insn, Void, [])
  | DG_EXIST -> (insn, Bool, [ receiver_type ])
  | DG_ADD | DG_ERASE -> (insn, Void, [ receiver_type ])
  | FTOS -> (insn, String, [ Int ])
  | op ->
      Printf.failwithf "builtin_type: unknown operator %s"
        (Instructions.show_instruction op)
        ()

let remove_cast (t : ain_type) e =
  match (t, e) with
  | Int, UnaryOp (FTOI, e) -> e
  | Float, UnaryOp (ITOF, e) -> e
  | LongInt, UnaryOp (ITOLI, e) -> e
  | _, _ -> e

let without_void =
  List.filter ~f:(function (Void : ain_type) -> false | _ -> true)

(* The parameter types of the other functions in [funcs] that have the name of
   [func]. Functions can be overloaded in AIN v11+. *)
let other_overloads funcs ~name ~arg_types func =
  if Ain.ain.vers < 11 then []
  else
    List.filter_map funcs ~f:(fun f ->
        if phys_equal f func || not (String.equal (name f) (name func)) then
          None
        else Some (without_void (arg_types f)))

let function_overloads (func : Ain.Function.t) =
  other_overloads
    (Array.to_list Ain.ain.func)
    ~name:(fun (f : Ain.Function.t) -> f.name)
    ~arg_types:Ain.Function.arg_types func

let hll_overloads lib (func : Ain.HLL.function_t) =
  other_overloads
    (Array.to_list Ain.ain.hll0
    |> List.filter ~f:(fun (l : Ain.HLL.t) -> String.equal l.name lib)
    |> List.concat_map ~f:(fun (l : Ain.HLL.t) -> Array.to_list l.functions))
    ~name:(fun (f : Ain.HLL.function_t) -> f.name)
    ~arg_types:Ain.HLL.arg_types func

(* True if the numeric cast of the argument [i] selects the callee, which takes
   [params], over the [overloads]. The callee takes the argument before the
   cast only by conversion. Without the cast, an overload that takes another
   numeric type or hll_param at [i] matches the argument at least as well. *)
let cast_selects_overload i params overloads =
  let param_at ps = match List.nth_exn ps i with Ref t -> t | t -> t in
  let callee_param = param_at params in
  List.exists overloads ~f:(fun o ->
      List.length o = List.length params
      &&
      let p = param_at o in
      (Type.is_scalar p || Poly.equal p HllParam)
      && not (Poly.equal p callee_param))

let remove_binop_cast (insn : Instructions.instruction) lhs rhs =
  match insn with
  | F_ADD | F_SUB | F_MUL | F_DIV | F_EQUALE | F_NOTE | F_LT | F_LTE | F_GT
  | F_GTE -> (
      match (lhs, rhs) with
      | UnaryOp (ITOF, _), UnaryOp (ITOF, _) -> (lhs, rhs)
      | _, _ -> (remove_cast Float lhs, remove_cast Float rhs))
  | LI_ADD | LI_SUB | LI_MUL | LI_DIV | LI_MOD -> (
      match (lhs, rhs) with
      | UnaryOp (ITOLI, _), UnaryOp (ITOLI, _) -> (lhs, rhs)
      | _, _ -> (remove_cast LongInt lhs, remove_cast LongInt rhs))
  | _ -> (lhs, rhs)

let unify_if_functype t t' =
  match (t, t') with
  | FuncType ftv, FuncType ftv' -> Type.TypeVar.unify func_type_unify ftv ftv'
  | Delegate dtv, Delegate dtv' -> Type.TypeVar.unify func_type_unify dtv dtv'
  | _ -> ()

let functype_conflict (t, t') =
  Printf.failwithf "type var conflict: %s <> %s" (show_func_type t)
    (show_func_type t') ()

let tvar_set_id node n ft =
  TypeVar.set_id func_type_unify node n ft
  |> Result.iter_error ~f:functype_conflict

let tvar_set_type node ft =
  TypeVar.set_type func_type_unify node ft
  |> Result.iter_error ~f:functype_conflict

class analyzer (hll_types : HllTypes.t) (func : Ain.Function.t)
  (struc : Ain.Struct.t option) =
  object (self)
    method analyze_lvalue =
      function
      | NullPlace -> (NullPlace, Type.Void)
      | Var (_, var) as l -> (l, var.type_)
      | IncDec (fix, op, lval) ->
          let l, t = self#analyze_lvalue lval in
          (IncDec (fix, op, l), t)
      | Slot (obj, key) as lvalue -> (
          let obj', ot = self#analyze_expr Any obj
          and key', kt = self#analyze_expr Int key in
          match (auto_deref ot, auto_deref kt) with
          | Array t, (Int | LongInt | Char | Enum _) -> (
              (* Indexes into interface arrays are doubled by the compiler. *)
              match (t, key') with
              | IFace _, Number n when Int32.(n % 2l = 0l) ->
                  (Elem (obj', Number Int32.(n / 2l)), t)
              | IFace _, BinaryOp (MUL, key', (Number 2l | EnumValue (_, 2l)))
                ->
                  (Elem (obj', key'), t)
              | IFace _, _ ->
                  Printf.failwithf "interface array index must be even: %s"
                    (show_expr key') ()
              | _ -> (Elem (obj', key'), t))
          | (Struct s | IFace s), Int -> (
              match key' with
              | Number n ->
                  let memb = Ain.ain.strt.(s).members.(Int32.to_int_exn n) in
                  (Member (obj', memb), memb.type_)
              | _ -> failwith "oops1")
          | _ ->
              Printf.failwithf "lvalue: %s\n ot: %s" (show_lvalue lvalue)
                (show_ain_type ot) ())
      | Pointee expr -> (
          let expr', t = self#analyze_expr Any expr in
          match t with
          | Ref t | VarRef t -> (Pointee expr', t)
          (* An interface value is itself the reference entity but is typed
             by its content type. *)
          | IFace _ as t -> (Pointee expr', t)
          | t ->
              Printf.failwithf "Pointee: unexpected non-reference type %s in %s"
                (show_ain_type t) (show_expr expr') ())
      | Elem _ | Member _ -> failwith "cannot happen"

    method private analyze_interface_value iface =
      function
      | NullPlace -> Null
      (* REFREF-origin: the interface value stored at a place *)
      | Pointee (Load lval) -> (
          match self#analyze_lvalue lval with
          | lval', IFace iface' when iface = iface' -> RefTo lval'
          | _, t ->
              Printf.failwithf "analyze_interface_value: expected %s, got %s"
                (show_ain_type (IFace iface))
                (show_ain_type t) ())
      | Pointee obj ->
          let obj', _ = self#analyze_expr Any obj in
          obj'
      | Slot (obj, Number n) -> (
          match self#analyze_expr Any obj with
          | obj', (Struct sno | Ref (Struct sno)) ->
              let struc = Ain.ain.strt.(sno) in
              let n = Int32.to_int_exn n in
              (* A variable declared with interface holds an object of
                 its own class, with the vtable offset 0. *)
              if
                not
                  ((sno = iface && n = 0)
                  || Array.exists struc.interfaces ~f:(fun i ->
                      i.struct_type = iface && i.vtable_offset = n))
              then
                Printf.failwithf
                  "analyze_interface_value: %s cannot be converted to %s"
                  struc.name Ain.ain.strt.(iface).name ();
              obj'
          | _, t ->
              Printf.failwithf
                "analyze_interface_value: expected struct, got %s"
                (show_ain_type t) ())
      | Slot (InterfaceCast (iface', obj), Void) when iface = iface' ->
          let obj', _ = self#analyze_expr Any obj in
          obj'
      | Slot
          ( TernaryOp
              ( (BinaryOp (EQUALE, Option obj, Number -1l) as cond),
                Number -1l,
                expr ),
            TernaryOp (cond', Number 0l, Void) )
        when contains_interface_expr expr obj && phys_equal cond cond' ->
          let expr, _ = self#analyze_expr Any (subst expr obj (Option obj)) in
          BinaryOp (PSEUDO_NULL_COALESCE, expr, Null)
      | Var (StructPage, _) -> Page StructPage
      | lval ->
          Printf.failwithf "analyze_interface_value: %s" (show_lvalue lval) ()

    method analyze_expr expected =
      function
      | Page StructPage as e ->
          let sno = match struc with None -> -1 | Some s -> s.id in
          (e, Ref (Struct sno))
      | Page _ as e -> failwith (show_expr e)
      | Number n as e -> (
          match (expected, n) with
          | Bool, 0l -> (Boolean false, Bool)
          | Bool, 1l -> (Boolean true, Bool)
          | Char, _ -> (Character n, Char)
          | Ref _, -1l -> (Null, Ref Any)
          | IFace _, -1l -> (Null, expected)
          (* In AIN v12, a variable of a struct or an array can be NULL. *)
          | (Array _ | Struct _), -1l when Ain.ain.vers >= 12 -> (Null, expected)
          | (FuncType _ as f), 0l -> (Null, f)
          | (FuncType ftv as f), n ->
              let func = Ain.ain.func.(Int32.to_int_exn n) in
              tvar_set_type ftv (Ain.Function.to_type func);
              (FuncAddr func, f)
          | (StructMember struc as t), _ ->
              (MemberPointer (struc, Int32.to_int_exn n), t)
          | IMainSystem, 0l -> (Null, IMainSystem)
          | Enum enum, _ -> (EnumValue (enum, n), expected)
          | _ -> (e, Int))
      | Boolean _ as e -> (e, Bool)
      | Character _ as e -> (e, Char)
      | Float _ as e -> (e, Float)
      | EnumValue (enum, _) as e -> (e, Enum enum)
      | String _ as e -> (e, String)
      | FuncAddr _ -> failwith "cannot happen"
      | MemberPointer _ -> failwith "cannot happen"
      | OmittedArg -> failwith "cannot happen"
      | BoundMethod (e, f) ->
          let e', _ = self#analyze_expr Any e in
          ( BoundMethod (e', f),
            Delegate (TypeVar.create (Type (Ain.Function.to_type f))) )
      | Load lval -> (
          match expected with
          | IFace iface -> (self#analyze_interface_value iface lval, expected)
          | _ ->
              let lval', t = self#analyze_lvalue lval in
              (Load lval', t))
      | RefTo lval -> (
          match expected with
          | IFace iface -> (self#analyze_interface_value iface lval, expected)
          | _ ->
              let lval', t = self#analyze_lvalue lval in
              (RefTo lval', Ref t))
      | TempRef (v, e) ->
          let e, _ = self#analyze_expr v.type_ e in
          (TempRef (v, e), Ref v.type_)
      | Null -> (
          match expected with
          | Delegate _ -> (Null, expected)
          | _ -> (Null, Ref Any))
      | Void -> (Void, Void)
      | Option e ->
          let e, t = self#analyze_expr expected e in
          (Option e, t)
      | New { struc; func = -1; args = [] } as e -> (e, Ref (Struct struc))
      | New { struc; func; args } -> (
          match
            self#analyze_expr Void (Call (Function Ain.ain.func.(func), args))
          with
          | Call (_, args), _ -> (New { struc; func; args }, Ref (Struct struc))
          | _ -> failwith "cannot happen")
      | ArrayLiteral [] -> (ArrayLiteral [], Array Any)
      | ArrayLiteral (e :: es) ->
          let expected_elem =
            match expected with Array t | Ref (Array t) -> t | _ -> Any
          in
          let e, et = self#analyze_expr expected_elem e in
          let es = List.map ~f:(fun e -> fst (self#analyze_expr et e)) es in
          (ArrayLiteral (e :: es), Array et)
      | Copy expr ->
          (* A copy yields a value, so strip any outer Ref from the operand type. *)
          let expr, t = self#analyze_expr expected expr in
          (Copy expr, auto_deref t)
      | UnaryOp (insn, e) -> self#analyze_unary_op insn e
      | BinaryOp (insn, lhs, rhs) -> self#analyze_binary_op insn lhs rhs
      | AssignOp (insn, lval, rhs) -> self#analyze_assign_op insn lval rhs
      | Call (f, args) ->
          (match f with
          | HllFunc (lib, func) ->
              HllTypes.infer_return hll_types lib func expected
          | _ -> ());
          self#analyze_call f args
      | TernaryOp (e1, e2, e3) ->
          let e1', _t1 = self#analyze_expr Bool e1
          and e2', t2 = self#analyze_expr expected e2
          and e3', t3 = self#analyze_expr expected e3 in
          (* A -1 opposite to an interface is NULL. *)
          let e2', t2 =
            match (e2, t3) with
            | Number -1l, IFace _ -> self#analyze_expr t3 e2
            | _ -> (e2', t2)
          in
          let e3', _ =
            match (e3, t2) with
            | Number -1l, IFace _ -> self#analyze_expr t2 e3
            | _ -> (e3', t3)
          in
          (TernaryOp (e1', e2', e3'), t2)
      | DelegateCast (expr, dg_type) ->
          let expr', _ = self#analyze_expr String expr in
          let t =
            Type.Delegate
              (TypeVar.create
                 (Id (dg_type, Ain.FuncType.to_type Ain.ain.delg.(dg_type))))
          in
          (* The DelegateCast annotation is no longer needed, so strip it out. *)
          (expr', t)
      | C_Ref (str, i) ->
          let str', _t1 = self#analyze_expr String str
          and i', _t2 = self#analyze_expr Int i in
          (C_Ref (str', i'), Char)
      | C_Assign (str, i, char) ->
          let str', _t1 = self#analyze_expr String str
          and i', _t2 = self#analyze_expr Int i
          and char', _t3 = self#analyze_expr Char char in
          (C_Assign (str', i', char'), Char)
      | PropertySet { obj; op; func; rhs } ->
          let obj, _ = self#analyze_expr Any obj in
          let arg_type =
            match
              List.filter (Ain.Function.arg_types func) ~f:(function
                | Void -> false
                | _ -> true)
            with
            | [ t ] -> t
            | _ -> failwith "non-unary property setter function"
          in
          let rhs, t = self#analyze_expr arg_type rhs in
          unify_if_functype arg_type t;
          let rhs = remove_cast arg_type rhs in
          (PropertySet { obj; op; func; rhs }, t)
      | InterfaceCast (struc, e) ->
          let e', _ = self#analyze_expr Any e in
          (InterfaceCast (struc, e'), IFace struc)
      | CondDecl (v, e) ->
          let e', _ = self#analyze_expr v.type_ e in
          (CondDecl (v, e'), Bool)
      | EnumCast (enum, e) ->
          let e', _ = self#analyze_expr Int e in
          (EnumCast (enum, e'), Enum enum)

    method private analyze_call callable args =
      let analyze_args ?(overloads = fun () -> [])
          ?(on_arg_type = fun _ _ -> ()) arg_types =
        let arg_types = without_void arg_types in
        List.mapi (List.zip_exn args arg_types) ~f:(fun i (arg, t) ->
            let arg', t' = self#analyze_expr t arg in
            on_arg_type i t';
            unify_if_functype t t';
            match (arg', t, t') with
            | UnaryOp ((FTOI | ITOF), _), _, _
              when cast_selects_overload i arg_types (overloads ()) ->
                arg'
            (* An integer is converted to an enum without an instruction. The
               value of an arithmetic operation is an integer. *)
            | _, Enum enum, t'
              when (match (t', arg') with
                     | (Int | LongInt | Bool), _ -> true
                     | ( _,
                         BinaryOp
                           ( ( ADD | SUB | MUL | DIV | MOD | LSHIFT | RSHIFT
                             | AND | OR | XOR ),
                             _,
                             _ ) ) ->
                         true
                     | _ -> false)
                   && cast_selects_overload i arg_types (overloads ()) ->
                EnumCast (enum, arg')
            | _ -> remove_cast t arg')
      in
      match callable with
      | Function func as expr ->
          let args =
            analyze_args
              ~overloads:(fun () -> function_overloads func)
              (Ain.Function.arg_types func)
          in
          (Call (expr, args), func.return_type)
      | FuncPtr (ft, expr) -> (
          match self#analyze_expr Any expr with
          | expr', FuncType ftv ->
              tvar_set_id ftv ft.id (Ain.FuncType.to_type Ain.ain.fnct.(ft.id));
              let args = analyze_args (Ain.FuncType.arg_types ft) in
              (Call (FuncPtr (ft, expr'), args), ft.return_type)
          | _, t ->
              Printf.failwithf "Functype expected, got %s" (show_ain_type t) ())
      | Delegate (dt, expr) -> (
          match self#analyze_expr Any expr with
          | expr', (Delegate dtv | Ref (Delegate dtv)) ->
              tvar_set_id dtv dt.id (Ain.FuncType.to_type Ain.ain.delg.(dt.id));
              let args = analyze_args (Ain.FuncType.arg_types dt) in
              (Call (Delegate (dt, expr'), args), dt.return_type)
          | _, t ->
              Printf.failwithf "Delegate expected, got %s" (show_ain_type t) ())
      | Method (this, func) ->
          let expr', _ = self#analyze_expr Any this in
          let args =
            analyze_args
              ~overloads:(fun () -> function_overloads func)
              (Ain.Function.arg_types func)
          in
          (Call (Method (expr', func), args), func.return_type)
      | HllFunc ("Array", func) as expr -> (
          (* Resolve hll_param using the type of the first argument, because
             the type parameter of CALLHLL instruction is incomplete. *)
          match self#analyze_expr (Array Any) (List.hd_exn args) with
          | _, (Array elem_ty | Ref (Array elem_ty)) ->
              let args =
                analyze_args
                  (HllTypes.param_types hll_types "Array" func
                  |> List.map ~f:(Type.replace_hll_param elem_ty))
              in
              ( Call (expr, args),
                Type.replace_hll_param elem_ty
                  (HllTypes.return_type hll_types "Array" func) )
          | _, t ->
              Printf.failwithf "Array expected, got %s" (show_ain_type t) ())
      | HllFunc (lib, func) as expr ->
          let args =
            analyze_args
              ~overloads:(fun () -> hll_overloads lib func)
              ~on_arg_type:(HllTypes.infer_param hll_types lib func)
              (HllTypes.param_types hll_types lib func)
          in
          (Call (expr, args), HllTypes.return_type hll_types lib func)
      | SysCall n as expr ->
          let syscall = Instructions.syscalls.(n) in
          let args = analyze_args syscall.arg_types in
          (Call (expr, args), syscall.return_type)
      | Builtin (insn, lval) ->
          let lval', t = self#analyze_lvalue lval in
          let insn', return_type, arg_types =
            builtin_type (auto_deref t) insn args
          in
          let args = analyze_args arg_types in
          (Call (Builtin (insn', lval'), args), return_type)
      | Builtin2 (insn, this) ->
          let this', t = self#analyze_expr Any this in
          let insn', return_type, arg_types =
            builtin_type (auto_deref t) insn args
          in
          let args = analyze_args arg_types in
          (Call (Builtin2 (insn', this'), args), return_type)

    method private analyze_unary_op insn e =
      let e', et = self#analyze_expr Any e in
      let t =
        match (insn, auto_deref et) with
        | FTOI, Float -> Int
        | ITOF, (Int | LongInt | Bool | Char | Enum _) -> Float
        | ITOLI, (Int | LongInt | Bool | Char | Enum _) -> LongInt
        | ITOB, (Int | LongInt | Bool | Char | Enum _) -> Bool
        | STOI, String -> Int
        | I_STRING, (Int | LongInt | Bool | Char | Enum _) -> String
        | (INV | COMPL), Int -> Int
        | F_INV, Float -> Float
        | NOT, t -> t
        | _ ->
            Printf.failwithf "analyze_unary_op (%s, %s)"
              (Instructions.show_instruction insn)
              (show_expr e) ()
      in
      (UnaryOp (insn, e'), t)

    method private analyze_binary_op insn lhs rhs =
      let result_type lt rt =
        match insn with
        | ADD | F_ADD | LI_ADD | S_ADD | SUB | F_SUB | LI_SUB | MUL | F_MUL
        | LI_MUL | DIV | F_DIV | LI_DIV | MOD | LI_MOD | S_MOD _ | LSHIFT
        | RSHIFT | AND | OR | XOR | PSEUDO_LOGAND | PSEUDO_LOGOR | OBJSWAP _
        | PSEUDO_NULL_COALESCE ->
            lt
        | S_PLUSA | S_PLUSA2 | PSEUDO_COMMA | DG_PLUSA | DG_MINUSA -> rt
        | EQUALE | S_EQUALE | F_EQUALE | R_EQUALE | NOTE | S_NOTE | F_NOTE
        | R_NOTE | LT | F_LT | S_LT | LTE | F_LTE | S_LTE | GT | F_GT | S_GT
        | GTE | F_GTE | S_GTE ->
            Bool
        | _ ->
            Printf.failwithf "analyze_binary_op: %s"
              (Instructions.show_instruction insn)
              ()
      in
      let result_insn lt _rt =
        match (insn, lt) with
        | EQUALE, Ref _ -> Instructions.R_EQUALE
        | NOTE, Ref _ -> R_NOTE
        (* Objects are compared by identity. *)
        | EQUALE, IFace _ -> R_EQUALE
        | NOTE, IFace _ -> R_NOTE
        | EQUALE, (Struct _ | Array _) when Ain.ain.vers >= 12 -> R_EQUALE
        | NOTE, (Struct _ | Array _) when Ain.ain.vers >= 12 -> R_NOTE
        | _, _ -> insn
      in
      let expected_arg_type =
        match insn with PSEUDO_LOGAND | PSEUDO_LOGOR -> Bool | _ -> Any
      in
      let expected_literal_type other_ty =
        match (insn, other_ty) with
        | (LT | GT | LTE | GTE), Bool -> Int
        | _ -> other_ty
      in
      (* If either side is a numeric literal, match it to the other side's type. *)
      match (insn, lhs, rhs) with
      | (LSHIFT | RSHIFT), _, _ ->
          let lhs', lt = self#analyze_expr expected_arg_type lhs in
          let rhs', rt = self#analyze_expr Int rhs in
          (BinaryOp (result_insn lt rt, lhs', rhs'), result_type lt rt)
      | _, _, Number _ ->
          let lhs', lt = self#analyze_expr expected_arg_type lhs in
          let rhs', rt = self#analyze_expr (expected_literal_type lt) rhs in
          (BinaryOp (result_insn lt rt, lhs', rhs'), result_type lt rt)
      | _, Number _, _ ->
          let rhs', rt = self#analyze_expr expected_arg_type rhs in
          let lhs', lt = self#analyze_expr (expected_literal_type rt) lhs in
          (BinaryOp (result_insn lt rt, lhs', rhs'), result_type lt rt)
      | _, _, _ ->
          let lhs, lt = self#analyze_expr expected_arg_type lhs
          and rhs, rt = self#analyze_expr expected_arg_type rhs in
          unify_if_functype lt rt;
          let lhs, rhs = remove_binop_cast insn lhs rhs in
          (BinaryOp (result_insn lt rt, lhs, rhs), result_type lt rt)

    method private analyze_assign_op insn lval rhs =
      let lval', lt = self#analyze_lvalue lval in
      let rhs', rt = self#analyze_expr lt rhs in
      match (lt, rt, insn) with
      | FuncType ftl, FuncType ftr, _ ->
          Type.TypeVar.unify func_type_unify ftl ftr;
          (AssignOp (insn, lval', rhs'), lt)
      | FuncType ftv, String, PSEUDO_FT_ASSIGNS ft_id ->
          tvar_set_id ftv ft_id (Ain.FuncType.to_type Ain.ain.fnct.(ft_id));
          (AssignOp (insn, lval', rhs'), String)
      | (Delegate dtl | Ref (Delegate dtl)), Delegate dtr, _
      | Delegate dtl, Ref (Delegate dtr), DG_ASSIGN ->
          Type.TypeVar.unify func_type_unify dtl dtr;
          (AssignOp (insn, lval', rhs'), lt)
      | ( (Int | Bool | LongInt | Char | Enum _),
          (Int | Bool | LongInt | Char | Enum _),
          _ )
      | Float, Float, _
      | FuncType _, Int, _
      | _, _, Instructions.S_ASSIGN
      | _, _, SR_ASSIGN ->
          let rhs' = remove_cast lt rhs' in
          (AssignOp (insn, lval', rhs'), lt)
      | Ref _, (Ref _ | Array _ | Struct _ | String), (ASSIGN | R_ASSIGN) ->
          (AssignOp (PSEUDO_REF_ASSIGN, lval', rhs'), lt)
      | IFace _, Ref Void, R_ASSIGN ->
          (AssignOp (PSEUDO_REF_ASSIGN, lval', rhs'), lt)
      | IFace i, IFace i', R_ASSIGN when i = i' ->
          (AssignOp (PSEUDO_REF_ASSIGN, lval', rhs'), lt)
      | Ref (Struct sno), IFace ino, ASSIGN when sno = ino ->
          (AssignOp (PSEUDO_REF_ASSIGN, lval', rhs'), lt)
      | Array _, Array _, PSEUDO_ARRAY_ASSIGN ->
          (AssignOp (insn, lval', rhs'), lt)
      | (Array _ | Ref (Array _)), (Array _ | Ref (Array _)), X_SET ->
          (AssignOp (insn, lval', rhs'), lt)
      | _ ->
          Stdio.eprintf "left type:  %s\nright type: %s\nop: %s\nexpr: %s"
            (show_ain_type lt) (show_ain_type rt)
            (Instructions.show_instruction insn)
            (show_expr (AssignOp (insn, lval, rhs)));
          failwith "cannot type"

    method private analyze_expr_opt expected =
      function
      | None -> None
      | Some e -> Some (fst (self#analyze_expr expected e))

    method analyze_statement stmt =
      {
        stmt with
        txt =
          (match stmt.txt with
          | VarDecl (var, None) -> VarDecl (var, None)
          | VarDecl (var, Some (insn, expr)) ->
              let expr', _ = self#analyze_expr var.type_ expr in
              let expr' = remove_cast var.type_ expr' in
              (match (var.type_, insn) with
              | FuncType ftv, PSEUDO_FT_ASSIGNS ft_id ->
                  tvar_set_id ftv ft_id
                    (Ain.FuncType.to_type Ain.ain.fnct.(ft_id))
              | _ -> ());
              VarDecl (var, Some (insn, expr'))
          | Expression expr -> (
              match self#analyze_expr Any expr with
              | Load (Member _), Array _ ->
                  (* For T_BatProg_Prog@SubHelpEffectExec in Evenicle *)
                  Stdio.eprintf
                    "Warning: %s: Removing array expression at statement \
                     position:\n"
                    func.name;
                  Block []
              | expr, _ -> Expression expr)
          | Label _ as stmt -> stmt
          | Block stmts -> Block (List.map stmts ~f:self#analyze_statement)
          | IfElse (cond, stmt1, stmt2) ->
              let cond', _ = self#analyze_expr Bool cond in
              IfElse
                ( cond',
                  self#analyze_statement stmt1,
                  self#analyze_statement stmt2 )
          | While (cond, stmt) ->
              let cond', _ = self#analyze_expr Bool cond in
              While (cond', self#analyze_statement stmt)
          | DoWhile (stmt, cond) ->
              let txt, _ = self#analyze_expr Bool cond.txt in
              DoWhile (self#analyze_statement stmt, { cond with txt })
          | Switch (id, expr, stmt) ->
              let expr', _ = self#analyze_expr Any expr in
              Switch (id, expr', self#analyze_statement stmt)
          | For (init, cond, inc, body) ->
              For
                ( Option.map ~f:self#analyze_statement init,
                  self#analyze_expr_opt Bool cond,
                  self#analyze_expr_opt Any inc,
                  self#analyze_statement body )
          | ForEach _ ->
              failwith "unexpected foreach statement in type analysis"
          | Break -> Break
          | Continue -> Continue
          | Goto _ as stmt -> stmt
          | Return None as s -> s
          | Return (Some expr) ->
              let expr', t = self#analyze_expr func.return_type expr in
              unify_if_functype t func.return_type;
              let expr' = remove_cast func.return_type expr' in
              Return (Some expr')
          | ScenarioJump _ as stmt -> stmt
          | Msg _ as stmt -> stmt
          | Assert expr ->
              let expr', _ = self#analyze_expr Bool expr in
              Assert expr');
      }
  end
