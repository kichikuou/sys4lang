(* Copyright (C) 2021 Nunuhara Cabbage <nunuhara@haniwa.technology>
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
open Jaf
open CompileError

(* The rules of types: type equality, values that a location accepts,
   references, lvalues, and overload resolution. The functions have no state.
   They report a violation as a compile error at [parent]. *)

let sprintf = Printf.sprintf

(* An lvalue is an expression which denotes a location that can be assigned
   to. A constant and the value of an enum have no location. In AIN v11+, a
   call that returns a reference is an lvalue. A "?." chain is an lvalue if
   its last element is. *)
let rec is_lvalue ctx = function
  | { ty = TyFunction _; _ } -> false
  | { node = Ident (_, (GlobalConstant _ | EnumValue _)); _ } -> false
  | { node = Member (_, _, ClassConst _); _ } -> false
  | { node = Ident _ | Member _ | Subscript _ | New _; _ } -> true
  | { node = Call _; ty = Ref _; _ } -> ctx.version >= 1100
  | { node = NullCond (_, body); _ } -> is_lvalue ctx body
  | _ -> false

(* True if [e] casts an interface value to a class. The value is the object,
   or NULL. *)
let is_class_cast (e : expression) =
  match e.node with
  | AsCast ({ ty = IFace _; _ }, { ty = Struct _; _ }) -> true
  | _ -> false

let is_object_type = function
  | String | Struct _ | Array _ | Delegate _ -> true
  | _ -> false

(* A value from which a reference can be made: NULL, a reference, this, and
   an lvalue. An interface value refers to an object. AIN v11+ can refer to
   the object that a call returns, and AIN v12 to the other temporary objects
   and to the object of a cast from an interface. *)
let rec is_referenceable ctx = function
  | { ty = NullType | Ref _ | IFace _; _ } -> true
  | { node = This; _ } -> true
  | { node = Call _; ty; _ } when ctx.version >= 1100 && is_object_type ty ->
      true
  | { node = ArrayLiteral _ | NullCoalesce _; _ } when ctx.version >= 1200 ->
      true
  | { node = Ternary (_, a, b); _ } when ctx.version >= 1200 ->
      is_referenceable ctx a && is_referenceable ctx b
  | e when ctx.version >= 1200 && is_class_cast e -> true
  | { node = Member (_, _, ClassProperty _); ty; _ } when is_scalar ty -> false
  | e -> is_lvalue ctx e

(* The type of a "?." chain whose value has the type [t] when the root is not
   NULL. A type that has no NULL value becomes an option, and an object
   becomes a reference to it. *)
let chain_type = function
  | ( Int | Bool | LongInt | Float | EnumType _ | String | Delegate _
    | FuncType _ ) as t ->
      Option t
  | (Struct _ | Array _) as t -> Ref t
  | t -> t

(* Implicit dereference: an expression of type "ref T" in a context that needs
   a value has the type T. In AIN v11+, this applies to a call and a new
   expression too. The value of a chain that refers to a scalar is an option.
   The value of a comma expression follows its right operand. *)
let rec maybe_deref ctx (e : expression) =
  match e with
  | {
   ty = Ref t;
   node = Ident _ | Member _ | ChainRoot | This | Cast _ | AsCast _;
   _;
  } ->
      e.ty <- t
  | { ty = Ref t; node = Call _ | New _; _ } when ctx.version >= 1100 ->
      e.ty <- t
  | { ty = Ref ((Struct _ | Array _) as t); node = NullCond _; _ } -> e.ty <- t
  | { ty = Ref t; node = NullCond _; _ } -> e.ty <- chain_type t
  | { ty = Ref t; node = Ternary (_, a, b); _ } ->
      maybe_deref ctx a;
      maybe_deref ctx b;
      e.ty <- t
  | { node = Seq (_, e2); _ } ->
      maybe_deref ctx e2;
      e.ty <- e2.ty
  | _ -> ()

let insert_rvalue_ref ctx e =
  if not (is_referenceable ctx e) then (
    e.node <- RvalueRef (clone_expr e);
    e.ty <- Ref e.ty)

let rec type_equal (expected : jaf_type) (actual : jaf_type) =
  match (expected, actual) with
  | TypeUnion (a, b), t -> type_equal a t || type_equal b t
  | Ref a, Ref b -> type_equal a b
  | Void, Void -> true
  (* An enum value is an integer. *)
  | (Int | Bool | LongInt | EnumType _), (Int | Bool | LongInt | EnumType _) ->
      true
  | Option a, Option b -> type_equal a b
  | Float, Float -> true
  | String, String -> true
  | Struct (_, a), Struct (_, b) -> a = -1 (* any struct *) || a = b
  | IFace (_, a), IFace (_, b) -> a = b
  | IMainSystem, (IMainSystem | Int) -> true
  | FuncType (Some (_, a)), FuncType (Some (_, b)) -> a = b
  | FuncType None, FuncType None -> true
  | Delegate (Some (_, a)), Delegate (Some (_, b)) -> a = b
  | Delegate None, Delegate None -> true
  | MemberPtr (s1, t1), MemberPtr (s2, t2) ->
      String.equal s1 s2 && type_equal t1 t2
  | NullType, (FuncType _ | Delegate _ | IMainSystem | IFace _ | NullType) ->
      true
  | HLLParam, HLLParam -> true
  (* array<void> is the array of any element type of an HLL declaration. *)
  | Array Void, Array _ -> true
  | Array a, Array b -> type_equal a b
  | VarRef a, VarRef b -> type_equal a b
  | HLLFunc, HLLFunc -> true
  | Void, _
  | Ref _, _
  | Int, _
  | Bool, _
  | LongInt, _
  | Float, _
  | String, _
  | Struct _, _
  | IFace _, _
  | EnumType _, _
  | Option _, _
  | IMainSystem, _
  | FuncType _, _
  | Delegate _, _
  | HLLParam, _
  | Array _, _
  | VarRef _, _
  | HLLFunc, _
  | TyFunction _, _
  | TyMethod _, _
  | NullType, _
  | MemberPtr _, _ ->
      false
  | Untyped, _ -> compiler_bug "expected type is untyped" None
  | (Unresolved _ | UnresolvedGeneric _), _ ->
      compiler_bug "expected type is unresolved" None

(* There is no conversion between bool and float. *)
let numeric_convertible (src : jaf_type) (dst : jaf_type) =
  match (src, dst) with Bool, Float | Float, Bool -> false | _ -> true

let type_castable (dst : jaf_type) (src : jaf_type) =
  match (dst, src) with
  (* FIXME: cast to void should be allowed *)
  | Void, _ -> compiler_bug "type checker cast to void type" None
  | ( (Int | LongInt | Bool | Float | String),
      (Int | LongInt | Bool | Float | EnumType _) ) ->
      numeric_convertible src dst
  | EnumType _, (Int | LongInt | Bool | EnumType _) -> true
  | _ -> false

(* Checks that the value of [actual] has the type [expected]. *)
let type_check ctx parent expected (actual : expression) =
  (match expected with Ref _ -> () | _ -> maybe_deref ctx actual);
  match actual.ty with
  | Untyped ->
      compiler_bug "tried to type check untyped expression" (Some parent)
  | NullType -> (
      match expected with
      | Ref _ | FuncType _ | Delegate _ | IMainSystem | IFace _ ->
          actual.ty <- expected
      | _ -> type_error expected (Some actual) parent)
  | a_t ->
      if not (type_equal expected a_t) then
        type_error expected (Some actual) parent

(* Checks that a reference to a value of the type [expected] can be made from
   [actual]. A chain that ends with a scalar member variable becomes a
   reference to the member, or NULL: the chain "?? NULL". *)
let ref_type_check parent expected (actual : expression) =
  (match actual with
  | {
   ty = Option t;
   node = NullCond (_, { node = Member (_, _, ClassVariable _); _ });
   _;
  }
    when is_scalar t ->
      actual.node <-
        NullCoalesce
          (clone_expr actual, make_expr ~ty:(Ref t) ~loc:actual.loc Null);
      actual.ty <- Ref t
  | _ -> ());
  match actual.ty with
  | NullType -> actual.ty <- Ref expected
  | Untyped ->
      compiler_bug "tried to type check untyped expression" (Some parent)
  | Ref t ->
      if not (type_equal expected t) then
        type_error (Ref expected) (Some actual) parent
  | _ ->
      if not (type_equal expected actual.ty) then
        type_error (Ref expected) (Some actual) parent

let type_check_numeric ctx parent (actual : expression) =
  maybe_deref ctx actual;
  match actual.ty with
  | Int | Bool | LongInt | Float | EnumType _ -> ()
  | Untyped ->
      compiler_bug "tried to type check untyped expression" (Some parent)
  | _ -> type_error Int (Some actual) parent

(* The name of the class or the interface of the object [actual] of a member
   access. In AIN v11+, the object can be a temporary object. *)
let type_check_member_lhs ctx parent (actual : expression) =
  match actual.ty with
  | Ref (Struct (name, _)) | IFace (name, _) -> name
  | Struct (name, _) -> (
      match actual.node with
      | Ident _ | Member _ | Subscript _ | This | ChainRoot | NullCond _ -> name
      | _ when ctx.version >= 1100 -> name
      | _ ->
          compile_error "Member access not allowed for temporary object" parent)
  | Untyped ->
      compiler_bug "tried to type check untyped expression" (Some parent)
  | _ -> type_error (Struct ("struct", 0)) (Some actual) parent

let check_not_array e =
  match e.ty with
  | Array _ | Ref (Array _) ->
      compile_error "array expression not allowed here" (ASTExpression e)
  | _ -> ()

(* An option is used only by "??", by a comparison with NULL, and by an
   expression statement. *)
let check_not_option (e : expression) =
  match e.ty with
  | Option _ ->
      compile_error
        (sprintf "%s cannot be used here" (jaf_type_to_string e.ty))
        (ASTExpression e)
  | _ -> ()

let is_builtin = function
  | Int | Float | String | Array _ | Delegate _ -> true
  | Ref (Int | Float | String | Array _ | Delegate _) -> true
  | _ -> false

let resolve_builtin ctx e name =
  let lib_name, builtin_getter =
    match e.ty with
    | Int | Ref Int -> ("Int", Bytecode.int_builtin_of_string)
    | Float | Ref Float -> ("Float", Bytecode.float_builtin_of_string)
    | String | Ref String -> ("String", Bytecode.string_builtin_of_string)
    | Array _ | Ref (Array _) -> ("Array", Bytecode.array_builtin_of_string)
    | Delegate _ | Ref (Delegate _) ->
        ("Delegate", Bytecode.delegate_builtin_of_string)
    | _ -> failwith "cannot happen"
  in
  match Hashtbl.find ctx.libraries lib_name with
  | Some l when ctx.version >= 800 -> (
      match find_hll_function l name with
      | Some _ -> Some (BuiltinHLL l)
      | None -> None)
  | _ -> (
      maybe_deref ctx e;
      match builtin_getter name with
      | Some b -> Some (BuiltinMethod b)
      | None -> None)

let insert_cast t (e : expression) =
  e.node <- Cast (t, clone_expr e);
  e.ty <- t

(* Converts the number [e] to the numeric type [t]. *)
let convert_numeric parent t (e : expression) =
  if not (numeric_convertible e.ty t) then type_error t (Some e) parent;
  insert_cast t e

(* An enum value is an int in an operation. *)
let enum_to_int (e : expression) =
  match e.ty with EnumType _ -> insert_cast Int e | _ -> ()

let type_coerce_numerics ctx parent op a b =
  type_check_numeric ctx parent a;
  type_check_numeric ctx parent b;
  enum_to_int a;
  enum_to_int b;
  let coerce t e =
    convert_numeric parent t e;
    t
  in
  let is_compare_op = function
    | Equal | NEqual | LT | GT | LTE | GTE -> true
    | _ -> false
  in
  match (a.ty, b.ty) with
  | Float, Float -> Float
  | Float, _ -> coerce Float b
  | _, Float -> coerce Float a
  | LongInt, LongInt -> LongInt
  | LongInt, Int when is_compare_op op -> LongInt
  | Int, LongInt when is_compare_op op -> LongInt
  | LongInt, _ -> coerce LongInt b
  | _, LongInt -> coerce LongInt a
  | Int, Int -> Int
  | Int, _ -> coerce Int b
  | _, Int -> coerce Int a
  | Bool, Bool -> (
      match op with
      | Equal | NEqual | LogOr | LogAnd | BitOr | BitAnd | BitXor -> Bool
      | _ -> compile_error "invalid operation on boolean type" parent)
  | _ -> compiler_bug "coerce_numerics: non-numeric type" (Some parent)

let check_lvalue ctx e parent =
  if not (is_lvalue ctx e) then not_an_lvalue_error e parent

let check_referenceable ctx e parent =
  if not (is_referenceable ctx e) then not_an_lvalue_error e parent

(*
 * Assigning to a functype or delegate variable is special.
 * The RHS should be an expression like &foo, which has type
 * 'ref function'. This is then converted into the declared
 * functype of the variable (if the prototypes match).
 *)
let check_functype_compatible ctx parent functype (expr : expression) =
  match (functype, expr.ty) with
  | Some (ft_name, _), TyFunction ft ->
      let fd = Hashtbl.find_exn ctx.functypes ft_name in
      if not (ft_compatible (ft_of_fundecl fd) ft) then
        type_error (FuncType functype) (Some expr) parent
  | Some (ft_name, _), FuncType (Some (ft2_name, _)) ->
      let ft = Hashtbl.find_exn ctx.functypes ft_name in
      let ft2 = Hashtbl.find_exn ctx.functypes ft2_name in
      if not (ft_compatible (ft_of_fundecl ft) (ft_of_fundecl ft2)) then
        type_error (FuncType functype) (Some expr) parent
  | Some _, String -> ()
  | Some _, NullType -> expr.ty <- FuncType functype
  | _ -> type_check ctx parent (FuncType functype) expr

(* If [expr] names a function or a method that has overloads, makes it name
   the overload of the type [ft]. *)
let select_overload_by_type ctx (expr : expression) ft =
  let select (f : fundecl) =
    List.find
      (find_functions ctx (mangled_name f))
      ~f:(fun f -> ft_compatible ft (ft_of_fundecl f))
  in
  match expr.node with
  | Member (obj, name, ClassMethod f) ->
      Option.iter (select f) ~f:(fun f ->
          expr.node <- Member (obj, name, ClassMethod f);
          expr.ty <- TyMethod (ft_of_fundecl f))
  | FuncAddr (name, Some f) ->
      Option.iter (select f) ~f:(fun f ->
          expr.node <- FuncAddr (name, Some f);
          expr.ty <- TyFunction (ft_of_fundecl f))
  | _ -> ()

(* A delegate takes a function "&f", a method, a lambda, a delegate of the
   same type, the name of a function in a string, and NULL. *)
let check_delegate_compatible ctx parent delegate (expr : expression) =
  match delegate with
  | Some (dg_name, dg_i) -> (
      let dt = ft_of_fundecl (Hashtbl.find_exn ctx.delegates dg_name) in
      let check ft =
        if not (ft_compatible dt ft) then
          type_error (Delegate delegate) (Some expr) parent
      in
      select_overload_by_type ctx expr dt;
      match (expr.ty, expr.node) with
      | TyMethod ft, _ -> check ft
      | TyFunction ft, FuncAddr _ ->
          check ft;
          insert_cast (TyMethod dt) expr
      | Delegate (Some (name, idx)), _ ->
          if not (String.equal name dg_name && dg_i = idx) then
            type_error (Delegate delegate) (Some expr) parent
      | NullType, _ -> expr.ty <- Delegate delegate
      | String, _ ->
          (* XXX: String -> Method conversion, but needs a delegate index
             for DG_STR_TO_METHOD instruction *)
          insert_cast (Delegate delegate) expr;
          expr.ty <- TyMethod dt
      | TyFunction _, _ -> type_error (Delegate delegate) (Some expr) parent
      | _ -> type_check ctx parent (Delegate delegate) expr)
  | None -> (
      match expr.ty with
      | Delegate None -> ()
      | _ -> type_check ctx parent (Delegate delegate) expr)

(* True if [e] has the two words of an hll_func argument: an object and a
   function number. *)
let is_hll_func_value (e : expression) =
  match (e.ty, e.node) with
  | TyMethod _, _ | TyFunction _, FuncAddr _ -> true
  | _ -> false

(* True if the class [class_name] implements the interface of the index
   [iface_index]. *)
let implements ctx class_name iface_index =
  match Hashtbl.find ctx.structs class_name with
  | Some s -> List.exists s.interfaces ~f:(fun (i, _) -> i.index = iface_index)
  | None -> false

(* Checks that [rhs] can be put in a location of the interface type [t]:
   NULL, a value of [t], or an object of a class that implements [t]. The
   object is converted to [t]. *)
let check_interface_value ctx parent t (rhs : expression) =
  maybe_deref ctx rhs;
  match (t, rhs.ty) with
  | IFace (_, i), Struct (name, _) when implements ctx name i ->
      rhs.node <- ToInterface (clone_expr rhs);
      rhs.ty <- t
  | _ -> type_check ctx parent t rhs

(* Checks that the value of [rhs] can be put in a location of the type [t]:
   the rule of initialization, assignment, value arguments, and value
   returns. *)
let rec check_assign ctx parent t (rhs : expression) =
  match (t, rhs.node) with
  | Array _, ArrayLiteral _ -> check_array_literal ctx parent t rhs
  | FuncType ft, _ -> check_functype_compatible ctx parent ft rhs
  | Delegate dg, _ -> check_delegate_compatible ctx parent dg rhs
  | TyFunction cb, _ -> (
      match rhs.ty with
      | TyFunction f ->
          if not (ft_compatible cb f) then type_error t (Some rhs) parent
      | _ -> type_error t (Some rhs) parent)
  | HLLFunc, _ ->
      if not (is_hll_func_value rhs) then type_error t (Some rhs) parent
  | TyMethod ft, _ -> (
      select_overload_by_type ctx rhs ft;
      match rhs.ty with
      | TyMethod m ->
          if not (ft_compatible ft m) then type_error t (Some rhs) parent
      | TyFunction f ->
          if not (ft_compatible ft f) then type_error t (Some rhs) parent;
          insert_cast (TyMethod ft) rhs
      | _ -> type_error t (Some rhs) parent)
  | (Int | LongInt | Bool | Float), _ ->
      type_check_numeric ctx parent rhs;
      convert_numeric parent t rhs
  | EnumType (_, i), _ -> (
      type_check_numeric ctx parent rhs;
      match rhs.ty with
      | Float -> type_error t (Some rhs) parent
      | EnumType (_, j) when i = j -> ()
      | _ -> insert_cast t rhs)
  | IFace _, _ -> check_interface_value ctx parent t rhs
  | Struct _, _ -> (
      match rhs.ty with
      | Ref t' when type_equal t t' -> ()
      | _ -> type_check ctx parent t rhs)
  | _ -> type_check ctx parent t rhs

(* Gives the array literal [e] the array type [t], and checks its elements
   against the element type. *)
and check_array_literal ctx parent t (e : expression) =
  match (t, e.node) with
  | Array elem_t, ArrayLiteral es ->
      List.iter es ~f:(fun a ->
          match elem_t with
          | Ref t -> ref_type_check parent t a
          | t -> check_assign ctx parent t a);
      e.ty <- t
  | _ -> type_error t (Some e) parent

let check_funarg_or_return ctx parent t (rhs : expression) =
  match (t, rhs.ty) with
  | FuncType _, String -> type_error t (Some rhs) parent
  | _ -> check_assign ctx parent t rhs

(* True if the property is declared with "ref". Its set accessor makes the
   property refer to another object. *)
let is_ref_property (p : property) =
  match p.type_spec.ty with Ref _ -> true | _ -> false

let is_interface_property (p : property) =
  match p.type_spec.ty with IFace _ -> true | _ -> false

(* Checks the statement "lhs <- rhs". The left side is a variable, a member,
   or an array element of a reference type or an interface type, or a ref
   property or a property of an interface type. *)
let check_ref_assign ctx parent (lhs : expression) (rhs : expression) =
  (* rhs must be a ref, or an lvalue in order to create a reference to it *)
  check_referenceable ctx rhs parent;
  (match rhs.node with Ternary _ -> () | _ -> maybe_deref ctx rhs);
  let rec check (lhs : expression) =
    let check_target = function
      | Ref t -> ref_type_check parent t rhs
      | IFace _ as t -> check_interface_value ctx parent t rhs
      | _ -> type_error (Ref rhs.ty) (Some lhs) parent
    in
    match lhs.node with
    | Ident (_, (LocalVariable v | GlobalVariable v | CapturedVariable (_, v)))
      ->
        check_target (variable_value_type v)
    | Member (_, _, ClassVariable _) | Subscript _ -> check_target lhs.ty
    | Member (_, _, ClassProperty p) ->
        if not (is_ref_property p || is_interface_property p) then
          compile_error "The left side of <- is not a ref property." parent;
        if Option.is_none (find_accessor p Set) then
          compile_error ("No set accessor: " ^ p.name) parent;
        check_target lhs.ty
    | NullCond (_, body) -> check body
    | This -> not_an_lvalue_error lhs parent
    | _ ->
        (* FIXME? this isn't really a _type_ error *)
        type_error (Ref rhs.ty) (Some lhs) parent
  in
  check lhs

(* The parameters of a callee, with the types that a call sees. *)
type signature = {
  params : variable list;
  types : jaf_type list;
  return : jaf_type;
}

let signature_of (f : fundecl) =
  {
    params = f.params;
    types = List.map f.params ~f:(fun p -> p.type_spec.ty);
    return = f.return.ty;
  }

(* Replaces the type parameter of a function of the Array library with the
   element type of the array. *)
let rec subst_hll_param elem_t = function
  | HLLParam -> elem_t
  | Ref HLLParam -> (
      match elem_t with Ref _ | IFace _ -> elem_t | t -> Ref t)
  | Ref t -> Ref (subst_hll_param elem_t t)
  | Array t -> Array (subst_hll_param elem_t t)
  | t -> t

(* The signature of the library function [f] as a method of a value of the
   type [receiver_ty]. The receiver is the first argument of the function. *)
let hll_method_signature receiver_ty (f : fundecl) =
  let subst =
    match receiver_ty with
    | Array t | Ref (Array t) -> subst_hll_param t
    | _ -> Fn.id
  in
  let params = List.tl_exn f.params in
  {
    params;
    types = List.map params ~f:(fun p -> subst p.type_spec.ty);
    return = subst f.return.ty;
  }

(* The types of the parameters of [f] in a call with the arguments [args]. A
   function of a library whose first argument is an array takes the element
   type of the array for its type parameter. *)
let parameter_types (f : fundecl) (args : expression option list) =
  let subst =
    match args with
    | Some { ty = Array t | Ref (Array t); _ } :: _ -> subst_hll_param t
    | _ -> Fn.id
  in
  List.map f.params ~f:(fun p -> subst p.type_spec.ty)

(* How well an argument matches a parameter of the type [param_t]: 3 for the
   same type, 2 for a type that needs no conversion, 1 for an implicit
   conversion. [None] if the argument cannot be passed. *)
let arg_match_score (param_t : jaf_type) (arg : expression) =
  let p = strip_ref param_t in
  let a = strip_ref arg.ty in
  match (p, a) with
  | HLLParam, _ -> Some 1
  | _ when jaf_type_equal p a -> Some 3
  | ( (FuncType _ | Delegate _),
      (TyFunction _ | TyMethod _ | FuncType _ | Delegate _ | NullType | String)
    ) ->
      Some 1
  | HLLFunc, (TyFunction _ | TyMethod _ | FuncType _ | NullType | String) ->
      Some 1
  | (Struct _ | IFace _ | Array _ | IMainSystem), NullType -> Some 2
  | IFace _, Struct _ -> Some 1
  | Array _, Array _ -> (
      match arg.node with
      | ArrayLiteral _ -> Some 1
      | _ -> if type_equal p a then Some 2 else None)
  | ( (Int | Bool | LongInt | Float | EnumType _),
      (Int | Bool | LongInt | Float | EnumType _) ) ->
      if type_equal p a then Some 2 else Some 1
  | (Untyped | Unresolved _ | UnresolvedGeneric _), _ -> None
  | _ -> if type_equal p a then Some 2 else None

(* Selects the candidate that matches each argument at least as well as the
   other candidates, and one argument better. Candidates with the same
   parameter types are one function, and the first of them is selected. A
   single candidate is selected without comparison; the caller checks its
   arguments. *)
let select_overload name (candidates : ('a * signature) list)
    (args : expression option list) parent =
  let scores (s : signature) =
    let rec loop (params : variable list) types args =
      match (params, types, args) with
      | [], _, [] -> Some []
      | _ :: params, t :: types, Some a :: args ->
          Option.both (arg_match_score t a) (loop params types args)
          |> Option.map ~f:(fun (s, rest) -> s :: rest)
      | p :: params, _ :: types, None :: args when Option.is_some p.initval ->
          Option.map (loop params types args) ~f:(fun rest -> 0 :: rest)
      | params, _, [] ->
          if List.for_all params ~f:(fun p -> Option.is_some p.initval) then
            Some []
          else None
      | _ -> None
    in
    loop s.params s.types args
  in
  let is_better a b =
    List.for_all2_exn a b ~f:( >= ) && List.exists2_exn a b ~f:( > )
  in
  let same_types (a : signature) (b : signature) =
    List.equal jaf_type_equal a.types b.types
  in
  match candidates with
  | [ c ] -> c
  | _ -> (
      let scored =
        List.filter_map candidates ~f:(fun ((_, s) as c) ->
            Option.map (scores s) ~f:(fun score -> (score, c)))
      in
      let is_best (score, (_, s)) =
        List.for_all scored ~f:(fun (score', (_, s')) ->
            phys_equal s s' || is_better score score' || same_types s s')
      in
      match (scored, List.find scored ~f:is_best) with
      | [], _ -> compile_error ("No matching overload of " ^ name) parent
      | _, Some (_, c) -> c
      | _, None -> compile_error ("Ambiguous call of " ^ name) parent)
