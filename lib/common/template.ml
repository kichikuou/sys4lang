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

(* Copies of the declarations of templates, with the type arguments in place
   of the type parameters. A template is copied as the parser made it: its
   types and names are not resolved. *)

open Base
open Jaf

(* The type parameters and their type arguments. *)
type substitution = (string * jaf_type) list

let make_substitution loc params (args : jaf_type list) : substitution =
  match List.zip params args with
  | Ok s -> s
  | Unequal_lengths ->
      CompileError.raise
        (Printf.sprintf "expected %d type arguments, got %d"
           (List.length params) (List.length args))
        loc

(* "ref T" is "ref U" if the type argument of T is "ref U". The location of a
   value that a hook takes has the type of the value without "ref". *)
let rec subst_type (s : substitution) (t : jaf_type) =
  match t with
  | Unresolved name ->
      Option.value (List.Assoc.find s name ~equal:String.equal) ~default:t
  | UnresolvedGeneric (name, args) ->
      UnresolvedGeneric (name, List.map args ~f:(subst_type s))
  | Ref t -> Ref (strip_ref (subst_type s t))
  | Array t -> Array (subst_type s t)
  | VarRef t -> VarRef (strip_ref (subst_type s t))
  | Option t -> Option (subst_type s t)
  | t -> t

(* The name of a type in the name of an instance: the type as the source
   writes it. *)
let rec type_name (t : jaf_type) =
  match t with
  | Unresolved name -> name
  | UnresolvedGeneric (name, args) -> instance_name name args
  | Ref t -> "ref " ^ type_name t
  | Array t -> "array<" ^ type_name t ^ ">"
  | t -> jaf_type_to_string t

(* The name of the instance of the template [name], such as
   "Pair<string, ref Item>". *)
and instance_name name args =
  name ^ "<" ^ String.concat ~sep:", " (List.map args ~f:type_name) ^ ">"

(* The name of a template and the type arguments of the name of an instance
   that [instance_name] makes. Returns [None] if [name] is not the name of an
   instance. *)
let parse_instance_name name =
  let tokens =
    String.concat_map name ~f:(function
      | ('<' | '>' | ',') as c -> Printf.sprintf " %c " c
      | c -> String.of_char c)
    |> String.split ~on:' '
    |> List.filter ~f:(Fn.non String.is_empty)
  in
  let is_name token =
    not (List.mem [ "<"; ">"; "," ] token ~equal:String.equal)
  in
  let rec parse_type = function
    | "ref" :: rest ->
        Option.map (parse_type rest) ~f:(fun (t, rest) -> (Ref t, rest))
    | "array" :: "<" :: rest -> (
        match parse_arguments rest with
        | Some ([ t ], rest) -> Some (Array t, rest)
        | _ -> None)
    | name :: "<" :: rest ->
        Option.map (parse_arguments rest) ~f:(fun (args, rest) ->
            (UnresolvedGeneric (name, args), rest))
    | "int" :: rest -> Some (Int, rest)
    | "lint" :: rest -> Some (LongInt, rest)
    | "float" :: rest -> Some (Float, rest)
    | "bool" :: rest -> Some (Bool, rest)
    | "string" :: rest -> Some (String, rest)
    | name :: rest when is_name name -> Some (Unresolved name, rest)
    | _ -> None
  and parse_arguments tokens =
    match parse_type tokens with
    | Some (t, "," :: rest) ->
        Option.map (parse_arguments rest) ~f:(fun (ts, rest) -> (t :: ts, rest))
    | Some (t, ">" :: rest) -> Some ([ t ], rest)
    | _ -> None
  in
  match tokens with
  | template :: "<" :: rest when is_name template -> (
      match parse_arguments rest with
      | Some (args, []) -> Some (template, args)
      | _ -> None)
  | _ -> None

let copy_type_spec s (ts : type_specifier) = { ts with ty = subst_type s ts.ty }

let copy_cast_type_spec s (ts : type_specifier) =
  let ts = copy_type_spec s ts in
  match ts.ty with Ref t -> { ts with ty = t } | _ -> ts

let rec copy_expr s (e : expression) : expression =
  let expr = copy_expr s in
  let node =
    match e.node with
    | ( ConstInt _ | ConstFloat _ | ConstChar _ | ConstString _ | FuncAddr _
      | MemberAddr _ | This | Null | ChainRoot ) as node ->
        node
    | Ident (name, k) -> (
        (* A type parameter as the name of a cast. A cast to "ref T" is the
           cast to T. *)
        match List.Assoc.find s name ~equal:String.equal with
        | Some (Ref t | t) -> Ident (type_name t, k)
        | None -> Ident (name, k))
    | Unary (op, a) -> Unary (op, expr a)
    | Binary (op, a, b) -> Binary (op, expr a, expr b)
    | Assign (op, a, b) -> Assign (op, expr a, expr b)
    | Seq (a, b) -> Seq (expr a, expr b)
    | Ternary (a, b, c) -> Ternary (expr a, expr b, expr c)
    | Cast (t, a) -> Cast (subst_type s t, expr a)
    | AsCast (a, ts) -> AsCast (expr a, copy_cast_type_spec s ts)
    | ToInterface a -> ToInterface (expr a)
    | Subscript (a, b) -> Subscript (expr a, expr b)
    | Member (a, name, k) -> Member (expr a, name, k)
    | Call (f, args, k) ->
        Call (expr f, List.map args ~f:(Option.map ~f:expr), k)
    | New ts -> New (copy_type_spec s ts)
    | DummyRef (v, a) -> DummyRef (copy_variable s v, expr a)
    | RvalueRef a -> RvalueRef (expr a)
    | Lambda f -> Lambda (copy_fundecl s f)
    | NullCond (root, body) -> NullCond (expr root, expr body)
    | NullCoalesce (a, b) -> NullCoalesce (expr a, expr b)
    | ArrayLiteral es -> ArrayLiteral (List.map es ~f:expr)
    | Generic (a, ts) -> Generic (expr a, List.map ts ~f:(copy_type_spec s))
    | CondDecl v -> CondDecl (copy_variable s v)
  in
  { e with node }

and copy_variable s (v : variable) =
  let type_spec =
    if v.is_cast_var then copy_cast_type_spec s v.type_spec
    else copy_type_spec s v.type_spec
  in
  {
    v with
    type_spec;
    array_dim = List.map v.array_dim ~f:(copy_expr s);
    initval = Option.map v.initval ~f:(copy_expr s);
    index = None;
  }

and copy_vardecls s (ds : vardecls) =
  let typespec =
    if List.exists ds.vars ~f:(fun v -> v.is_cast_var) then
      copy_cast_type_spec s ds.typespec
    else copy_type_spec s ds.typespec
  in
  { ds with typespec; vars = List.map ds.vars ~f:(copy_variable s) }

and copy_stmt s (st : statement) : statement =
  let expr = copy_expr s in
  let stmt = copy_stmt s in
  let node =
    match st.node with
    | ( EmptyStatement | Label _ | Goto _ | Continue | Break | Default | Jump _
      | Message _ ) as node ->
        node
    | Declarations ds -> Declarations (copy_vardecls s ds)
    | Expression e -> Expression (expr e)
    | Compound sts -> Compound (List.map sts ~f:stmt)
    | If (e, a, b) -> If (expr e, stmt a, stmt b)
    | While (e, a) -> While (expr e, stmt a)
    | DoWhile (e, a) -> DoWhile (expr e, stmt a)
    | For (a, b, c, d) ->
        For (stmt a, Option.map b ~f:expr, Option.map c ~f:expr, stmt d)
    | ForEach fe ->
        ForEach
          {
            fe with
            elem = copy_variable s fe.elem;
            index = Option.map fe.index ~f:(copy_variable s);
            container = expr fe.container;
            body = stmt fe.body;
          }
    | Switch (e, sts) -> Switch (expr e, List.map sts ~f:stmt)
    | Case e -> Case (expr e)
    | Return e -> Return (Option.map e ~f:expr)
    | Jumps e -> Jumps (expr e)
    | RefAssign (a, b) -> RefAssign (expr a, expr b)
    | ObjSwap (a, b) -> ObjSwap (expr a, expr b)
  in
  { st with node; delete_vars = [] }

and copy_fundecl s (f : fundecl) =
  {
    f with
    return = copy_type_spec s f.return;
    params = List.map f.params ~f:(copy_variable s);
    body = Option.map f.body ~f:(List.map ~f:(copy_stmt s));
    index = None;
  }

let copy_property s (p : property) =
  {
    p with
    type_spec = copy_type_spec s p.type_spec;
    accessors =
      List.map p.accessors ~f:(fun a -> { a with func = copy_fundecl s a.func });
    backing_field = Option.map p.backing_field ~f:(copy_variable s);
  }

let copy_struct_declaration s = function
  | AccessSpecifier _ as d -> d
  | MemberDecl ds -> MemberDecl (copy_vardecls s ds)
  | Constructor f -> Constructor (copy_fundecl s f)
  | Destructor f -> Destructor (copy_fundecl s f)
  | Method f -> Method (copy_fundecl s f)
  | Property p -> Property (copy_property s p)

(* The name of a member of the class template [template_name] in its instance
   [instance_name]: the constructor and the destructor have the name of the
   instance. Both names are unqualified. *)
let instance_member_name ~template_name ~instance_name name =
  if String.equal name template_name then instance_name
  else if String.equal name ("~" ^ template_name) then "~" ^ instance_name
  else name

(* The instance of the class template [t] for the type arguments [args], and
   the definitions of its methods. [definitions] are the definitions of the
   methods of [t] outside of the class. The name of a definition in the
   result is qualified with the name of the instance. *)
let instantiate_class (t : structdecl) definitions args loc =
  let name = instance_name t.name args in
  let template_name = snd (Util.parse_qualified_name t.name) in
  let member_name =
    instance_member_name ~template_name
      ~instance_name:(snd (Util.parse_qualified_name name))
  in
  let s = make_substitution loc t.type_params args in
  let decls =
    List.map t.decls ~f:(fun d ->
        let d = copy_struct_declaration s d in
        (match d with
        | Constructor f | Destructor f -> f.name <- member_name f.name
        | _ -> ());
        d)
  in
  let instance =
    {
      t with
      name;
      type_params = [];
      interfaces = List.map t.interfaces ~f:(copy_type_spec s);
      decls;
    }
  in
  let methods =
    List.map definitions ~f:(fun (def : fundecl) ->
        let s = make_substitution def.loc def.class_type_params args in
        let f = { (copy_fundecl s def) with class_type_params = [] } in
        f.name <-
          name ^ "::" ^ member_name (snd (Util.parse_qualified_name def.name));
        Function f)
  in
  StructDef instance :: methods

(* The instance of the delegate template [t] for the type arguments [args]. *)
let instantiate_delegate (t : fundecl) args loc =
  let s = make_substitution loc t.type_params args in
  { (copy_fundecl s t) with name = instance_name t.name args; type_params = [] }

(* The instance of the function template or the method template [t] for the
   type arguments [args]. Its name is the name of [t] with the type
   arguments. *)
let instantiate_function (t : fundecl) args loc =
  let s = make_substitution loc t.type_params args in
  { (copy_fundecl s t) with name = instance_name t.name args; type_params = [] }

(* The return type and the parameter types of the function template [f], with
   the type parameters named by their positions. *)
let template_signature (f : fundecl) =
  let s =
    List.mapi f.type_params ~f:(fun i p ->
        (p, Unresolved (Printf.sprintf "<%d>" i)))
  in
  let subst (t : type_specifier) = subst_type s t.ty in
  (subst f.return, List.map f.params ~f:(fun p -> subst p.type_spec))

let same_type_param_count (a : fundecl) (b : fundecl) =
  List.length a.type_params = List.length b.type_params

(* True if the function templates [a] and [b] have the same parameter types
   and return type, when the type parameters are named by their positions. *)
let same_signature (a : fundecl) (b : fundecl) =
  let ra, pa = template_signature a and rb, pb = template_signature b in
  same_type_param_count a b && jaf_type_equal ra rb
  && List.equal jaf_type_equal pa pb

(* True if the function templates [a] and [b] have the same parameter types,
   when the type parameters are named by their positions and "ref" is removed
   from the parameter types. *)
let same_params_except_ref (a : fundecl) (b : fundecl) =
  let params f = List.map (snd (template_signature f)) ~f:strip_ref in
  same_type_param_count a b && List.equal jaf_type_equal (params a) (params b)
