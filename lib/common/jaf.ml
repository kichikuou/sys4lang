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
open Printf

type location = Lexing.position * Lexing.position

let dummy_location = (Lexing.dummy_pos, Lexing.dummy_pos)

type unary_op =
  | UPlus
  | UMinus
  | LogNot
  | BitNot
  | PreInc
  | PreDec
  | PostInc
  | PostDec

type binary_op =
  | Plus
  | Minus
  | Times
  | Divide
  | Modulo
  | Equal
  | NEqual
  | RefEqual
  | RefNEqual
  | LT
  | GT
  | LTE
  | GTE
  | LogOr
  | LogAnd
  | BitOr
  | BitXor
  | BitAnd
  | LShift
  | RShift

type assign_op =
  | EqAssign
  | PlusAssign
  | MinusAssign
  | TimesAssign
  | DivideAssign
  | ModuloAssign
  | OrAssign
  | XorAssign
  | AndAssign
  | LShiftAssign
  | RShiftAssign
  | CharAssign

type jaf_type =
  | Untyped
  | Unresolved of string
  (* A name with type arguments, as written in the source. *)
  | UnresolvedGeneric of string * jaf_type list
  | Void
  | Int
  | LongInt
  | Bool
  | Float
  | String
  | Struct of string * int
  (* An interface value refers to an object. The source writes its type
     "ref I". *)
  | IFace of string * int
  | EnumType of string * int
  (* A value that can be absent: the result of an enum's Parse function. *)
  | Option of jaf_type
  | Ref of jaf_type
  | Array of jaf_type
  | VarRef of jaf_type
  | HLLParam
  | HLLFunc
  | Delegate of (string * int) option
  | FuncType of (string * int) option
  | IMainSystem
  | NullType
  | TyFunction of function_type
  | TyMethod of function_type
  | MemberPtr of string * jaf_type
  | TypeUnion of jaf_type * jaf_type

and function_type = jaf_type list * jaf_type

let jaf_type_equal (a : jaf_type) b = Poly.equal a b

let ft_compatible (args, ret) (args', ret') =
  jaf_type_equal ret ret'
  && List.length args = List.length args'
  && List.for_all2_exn args args' ~f:jaf_type_equal

let is_scalar = function
  | Int | Bool | Float | LongInt | FuncType _ | EnumType _ -> true
  | _ -> false

let is_ref = function Ref _ -> true | _ -> false
let strip_ref = function Ref t -> t | t -> t

let is_ref_scalar = function
  | Ref (Int | Bool | Float | LongInt | FuncType _ | EnumType _) -> true
  | _ -> false

let rec array_base_and_rank = function
  | Array t ->
      let b, r = array_base_and_rank t in
      (b, r + 1)
  | b -> (b, 0)

let array_rank t = snd (array_base_and_rank t)

type type_specifier = { mutable ty : jaf_type; location : location }
type variable_type = Parameter | LocalVar | GlobalVar | ClassVar

(* Expressions, statements, and declarations refer to declaration records, and
   the references can make cycles. Compare these values with phys_equal, not
   with polymorphic equality or hashing. *)
type ident_type =
  | UnresolvedIdent
  | LocalVariable of variable
  (* A variable of an enclosing function, in a lambda. The number is the
     nesting depth from the lambda to that function; the function that
     contains the lambda is 1. *)
  | CapturedVariable of int * variable
  | GlobalVariable of variable
  | GlobalConstant of variable
  (* The value of an enum, by its name. *)
  | EnumValue of jaf_enum * string
  | FunctionName of string
  (* The key of function templates in the template table of the context. *)
  | TemplateName of string
  | HLLName of library
  | System
  | BuiltinFunction of Bytecode.builtin

and member_type =
  | UnresolvedMember
  | ClassVariable of variable
  | ClassConst of variable
  | ClassMethod of fundecl
  | ClassProperty of property
  (* The key of method templates in the template table of the context. *)
  | MethodTemplate of string
  | HLLFunction of library * string
  | SystemFunction of Bytecode.syscall
  | BuiltinMethod of Bytecode.builtin
  | BuiltinHLL of library
  (* A function of an enum that takes the value of the enum as its first
     argument. *)
  | EnumFunction of fundecl

and call_type =
  | UnresolvedCall
  | FunctionCall of fundecl
  | MethodCall of fundecl
  (* The call of a constructor of the object of a new expression. *)
  | ConstructorCall of fundecl
  | HLLCall of library * fundecl
  | SystemCall of Bytecode.syscall
  | BuiltinCall of Bytecode.builtin
  | FuncTypeCall of fundecl
  | DelegateCall of fundecl

and expression = {
  mutable ty : jaf_type;
  mutable node : ast_expression;
  loc : location;
}

and ast_expression =
  | ConstInt of int
  | ConstFloat of float
  | ConstChar of string
  | ConstString of string
  | Ident of string * ident_type
  | FuncAddr of string * fundecl option
  | MemberAddr of string * variable
  | Unary of unary_op * expression
  | Binary of binary_op * expression * expression
  | Assign of assign_op * expression * expression
  | Seq of expression * expression
  | Ternary of expression * expression * expression
  | Cast of jaf_type * expression
  (* "e as T": casts an interface reference or class to a class or interface
     via X_ICAST. *)
  | AsCast of expression * type_specifier
  (* The implicit conversion of an object of a class to an interface that
     the class implements. The type of the expression is the interface. *)
  | ToInterface of expression
  | Subscript of expression * expression
  | Member of expression * string * member_type
  | Call of expression * expression option list * call_type
  | New of type_specifier
  | DummyRef of variable * expression
  | RvalueRef of expression
  | This
  | Null
  | Lambda of fundecl
  (* [NullCond (root, body)] is a chain that starts with "root?.". The body is
     evaluated only if the root is not NULL. [ChainRoot] in the body stands
     for the value of the root: "a?.b.c()" is
     [NullCond (a, Call (Member (Member (ChainRoot, b), c), []))]. *)
  | NullCond of expression * expression
  | ChainRoot
  | NullCoalesce of expression * expression
  | ArrayLiteral of expression list
  (* A name or a member access with type arguments. *)
  | Generic of expression * type_specifier list
  (* The condition "e is T x" of an if statement. The initializer of the
     variable x is the cast e as T. *)
  | CondDecl of variable

and statement = {
  mutable node : ast_statement;
  mutable delete_vars : variable list;
  loc : location;
}

and ast_statement =
  | EmptyStatement
  | Declarations of vardecls
  | Expression of expression
  | Compound of statement list
  | Label of string
  | If of expression * statement * statement
  | While of expression * statement
  | DoWhile of expression * statement
  | For of statement * expression option * expression option * statement
  | ForEach of foreach
  | Goto of string
  | Continue
  | Break
  | Switch of expression * statement list
  | Case of expression
  | Default
  | Return of expression option
  | Jump of string
  | Jumps of expression
  | Message of string
  | RefAssign of expression * expression
  | ObjSwap of expression * expression

(* A foreach statement declares the variables [elem] and [index]. Their types
   come from the type of [container]. *)
and foreach = {
  reverse : bool;
  elem : variable;
  index : variable option;
  container : expression;
  body : statement;
}

and variable = {
  name : string;
  location : location;
  array_dim : expression list;
  is_const : bool;
  mutable is_private : bool;
  kind : variable_type;
  type_spec : type_specifier;
  mutable initval : expression option;
  mutable index : int option;
  save_name : string option;
  (* True for the variable of "var x = T(e)" and of "e is T x". *)
  is_cast_var : bool;
}

and vardecls = {
  decl_loc : location;
  is_const_decls : bool;
  typespec : type_specifier;
  vars : variable list;
}

and fundecl = {
  mutable name : string;
  loc : location;
  return : type_specifier;
  mutable params : variable list;
  mutable body : statement list option;
  is_label : bool;
  is_lambda : bool;
  (* True for a static method, and for a lambda in a static method. *)
  mutable is_static : bool;
  (* The type parameters of a function template or a method template. *)
  type_params : string list;
  (* The type parameters of the class, in a method definition outside of a
     class template. *)
  class_type_params : string list;
  mutable is_private : bool;
  mutable index : int option;
  mutable class_name : string option;
  mutable class_index : int option;
}

and accessor_kind = Get | Set | Add | Remove | Preset | Postset | Post

(* An accessor or a hook of a property or an event. The name of [func] is the
   name of the property, "::", and the name of the kind. *)
and accessor = {
  kind : accessor_kind;
  func : fundecl;
  (* True if the source has no body for the accessor. *)
  is_auto : bool;
}

(* A property or an event. An event without accessors has no accessors here
   either. [backing_field] is the member named "<name>" that holds the value of
   an auto-implemented property or event. *)
and property = {
  name : string;
  is_event : bool;
  type_spec : type_specifier;
  accessors : accessor list;
  backing_field : variable option;
  mutable is_private : bool;
  loc : location;
}

(* [values] are in the order of declaration. [functions] are the functions
   that the compiler generates for the enum. *)
and jaf_enum = {
  name : string;
  loc : location;
  index : int;
  values : (string * int) list;
  functions : fundecl list;
}

(* [functions] maps a name to its overloads. The index of an HLL function is
   its position in the library. *)
and library = {
  hll_name : string;
  mutable index : int option;
  functions : (string, fundecl list) Hashtbl.t;
}

let accessor_kind_to_string = function
  | Get -> "get"
  | Set -> "set"
  | Add -> "add"
  | Remove -> "remove"
  | Preset -> "preset"
  | Postset -> "postset"
  | Post -> "post"

let find_accessor (p : property) (kind : accessor_kind) =
  List.find p.accessors ~f:(fun a -> Poly.equal a.kind kind)

let make_expr ?(ty = Untyped) ?(loc = dummy_location) node = { ty; node; loc }
let clone_expr (e : expression) = { e with loc = e.loc }

let ft_of_fundecl fundecl =
  let args = List.map fundecl.params ~f:(fun p -> p.type_spec.ty) in
  let ret = fundecl.return.ty in
  (args, ret)

let is_constructor (f : fundecl) =
  match f.class_name with
  | Some s -> String.equal f.name (snd (Util.parse_qualified_name s))
  | _ -> false

(* A variable of these types takes two slots: a page and an index, or an
   object and a vtable offset. *)
let is_two_slot_type = function
  | IFace _ | VarRef _ -> true
  | t -> is_ref_scalar t

(* The number of slots of a variable in a page. *)
let variable_slots (v : variable) =
  if v.is_cast_var || is_two_slot_type v.type_spec.ty then 2 else 1

(* The type of the variable as an expression. The element variable of a
   foreach statement and the parameter of a hook have the type varref<T>, and
   refer to a value of the type T. The variable of "var x = C(e)" or
   "e is C x" refers to an object of the class C. *)
let variable_value_type (v : variable) =
  match v.type_spec.ty with
  | VarRef ((Ref _ | IFace _) as t) -> t
  | VarRef t -> Ref t
  | Struct _ as t when v.is_cast_var -> Ref t
  | t -> t

(* The AIN name of the method [name] of the class [class_name]. *)
let method_mangled_name class_name name =
  let _, s = Util.parse_qualified_name class_name in
  if String.equal name s then class_name ^ "@0"
  else if String.equal name ("~" ^ s) then class_name ^ "@1"
  else class_name ^ "@" ^ name

let static_method_mangled_name class_name name = class_name ^ "::" ^ name

(* The name of a lambda in a static method has no class. *)
let mangled_name fdecl =
  match fdecl.class_name with
  | Some _ when fdecl.is_static && fdecl.is_lambda -> fdecl.name
  | Some s when fdecl.is_static -> static_method_mangled_name s fdecl.name
  | Some s -> method_mangled_name s fdecl.name
  | None -> fdecl.name

type access_specifier = Public | Private

type struct_declaration =
  | AccessSpecifier of access_specifier
  | MemberDecl of vardecls
  | Constructor of fundecl
  | Destructor of fundecl
  | Method of fundecl
  | Property of property

type structdecl = {
  name : string;
  is_class : bool;
  loc : location;
  (* The type parameters of a class template. *)
  type_params : string list;
  (* The interfaces that the class implements. *)
  interfaces : type_specifier list;
  decls : struct_declaration list;
}

type interfacedecl = {
  name : string;
  loc : location;
  decls : struct_declaration list;
}

type enumdecl = {
  name : string option;
  loc : location;
  values : (string * expression option) list;
}

type global_group = { name : string; loc : location; vardecls : vardecls list }

type declaration =
  | Function of fundecl
  | Global of vardecls
  | GlobalGroup of global_group
  | FuncTypeDef of fundecl
  | DelegateDef of fundecl
  | StructDef of structdecl
  | InterfaceDef of interfacedecl
  | Enum of enumdecl

type ast_node =
  | ASTExpression of expression
  | ASTStatement of statement
  | ASTVariable of variable
  | ASTDeclaration of declaration
  | ASTStructDecl of struct_declaration
  | ASTType of type_specifier

let ast_node_pos = function
  | ASTExpression e -> e.loc
  | ASTStatement s -> s.loc
  | ASTVariable v -> v.location
  | ASTDeclaration d -> (
      match d with
      | Function f -> f.loc
      | Global d -> d.decl_loc
      | GlobalGroup gg -> gg.loc
      | FuncTypeDef f -> f.loc
      | DelegateDef f -> f.loc
      | StructDef s -> s.loc
      | InterfaceDef i -> i.loc
      | Enum e -> e.loc)
  | ASTStructDecl d -> (
      match d with
      | AccessSpecifier _ -> dummy_location
      | MemberDecl d -> d.decl_loc
      | Constructor f -> f.loc
      | Destructor f -> f.loc
      | Method f -> f.loc
      | Property p -> p.loc)
  | ASTType t -> t.location

(* A member of a class, by its name. The overloads of a method are in the
   function table of the context. *)
type member =
  | MemberVariable of variable
  | MemberMethod
  | MemberStaticMethod
  | MemberProperty of property
  (* The key of the method templates in the template table of the context. *)
  | MemberMethodTemplate of string

let new_library hll_name index (functions : fundecl list) =
  let table = Hashtbl.create (module String) in
  List.iter functions ~f:(fun f -> Hashtbl.add_multi table ~key:f.name ~data:f);
  Hashtbl.map_inplace table ~f:List.rev;
  { hll_name; index; functions = table }

(* The function of [lib] with the given name. If the name is overloaded, this
   is the first overload. *)
let find_hll_function (lib : library) name =
  List.hd (Hashtbl.find_multi lib.functions name)

(* One function of an overload set. [decl] is a declaration without a body: a
   prototype, or a method declaration in a class. [def] is the definition. An
   entry has at least one of them, and both have the same index. *)
type function_entry = {
  mutable decl : fundecl option;
  mutable def : fundecl option;
}

(* A class or an interface. [interfaces] are the interfaces that a class
   implements, with the offset of each in [vtable]. The vtable of a class has
   the implementations of the methods of its interfaces; the vtable of an
   interface has its methods, in the order of declaration. *)
type jaf_struct = {
  name : string;
  loc : location;
  index : int;
  is_interface : bool;
  members : (string, member) Hashtbl.t;
  mutable interfaces : (jaf_struct * int) list;
  mutable vtable : function_entry list;
}

let new_jaf_struct ?(is_interface = false) name loc index =
  {
    name;
    loc;
    index;
    is_interface;
    members = Hashtbl.create (module String);
    interfaces = [];
    vtable = [];
  }

(* Gives a number to each name, in the order of first use. A name keeps its
   number while the table exists. *)
type numbering = { numbers : (string, int) Hashtbl.t; mutable next : int }

let new_numbering () = { numbers = Hashtbl.create (module String); next = 0 }

let number_of_name numbering name =
  Hashtbl.find_or_add numbering.numbers name ~default:(fun () ->
      let n = numbering.next in
      numbering.next <- n + 1;
      n)

(* An instance of a class template or a delegate template: the name of the
   template, the type arguments, and the declarations of the instance before
   registration. *)
type type_instance = {
  template : string;
  args : jaf_type list;
  mutable decls : declaration list;
}

(* The templates, and their instances. A template is not type-checked; an
   instance is a copy of it with the type arguments in place of the type
   parameters, and is an ordinary declaration. *)
type templates = {
  classes : (string, structdecl) Hashtbl.t;
  (* The definitions of the methods of a class template outside of the class,
     by the name of the class template. *)
  class_methods : (string, fundecl list) Hashtbl.t;
  delegates : (string, fundecl) Hashtbl.t;
  (* Function templates by name, and method templates by the name of the
     class, "::", and the name of the method. *)
  function_templates : (string, function_entry list) Hashtbl.t;
  (* The declarations of the instances that the later passes have not
     processed. Whoever makes instances takes them from here. *)
  pending : declaration list Queue.t;
  (* The instances of class templates and delegate templates by their
     names. *)
  type_instances : (string, type_instance) Hashtbl.t;
  (* The instances of function templates and method templates by their AIN
     names, with the template entries that they are made from. *)
  function_instances : (string, (function_entry * fundecl) list) Hashtbl.t;
}

type context = {
  ain : Ain.t;
  version : int; (* ain_major_version * 100 + ain_minor_version *)
  globals : (string, variable) Hashtbl.t;
  structs : (string, jaf_struct) Hashtbl.t;
  (* The indices of the types in the AIN tables. *)
  struct_numbers : numbering;
  functype_numbers : numbering;
  delegate_numbers : numbering;
  enum_numbers : numbering;
  enums : (string, jaf_enum) Hashtbl.t;
  (* Maps a mangled name to its overloads. *)
  functions : (string, function_entry list) Hashtbl.t;
  functypes : (string, fundecl) Hashtbl.t;
  delegates : (string, fundecl) Hashtbl.t;
  libraries : (string, library) Hashtbl.t;
  templates : templates;
}

let new_function_entry (f : fundecl) =
  if Option.is_some f.body then { decl = None; def = Some f }
  else { decl = Some f; def = None }

(* The record that stands for the function in the AST: the definition if it
   exists, else the declaration. *)
let entry_fundecl = function
  | { def = Some f; _ } | { def = None; decl = Some f } -> f
  | { def = None; decl = None } -> failwith "empty function entry"

let find_functions ctx name =
  List.map (Hashtbl.find_multi ctx.functions name) ~f:entry_fundecl

(* The function with the given mangled name. If the name is overloaded, this
   is the first overload. *)
let find_function ctx name = List.hd (find_functions ctx name)

(* The entry that holds the record [f]. *)
let function_entry_of ctx (f : fundecl) =
  let holds = Option.exists ~f:(phys_equal f) in
  List.find
    (Hashtbl.find_multi ctx.functions (mangled_name f))
    ~f:(fun e -> holds e.decl || holds e.def)

(* True if [a] and [b] are the records of the same function. A function has a
   record for its declaration and another for its definition. *)
let same_function ctx (a : fundecl) (b : fundecl) =
  phys_equal a b
  ||
  match function_entry_of ctx a with
  | Some { decl; def } ->
      Option.exists decl ~f:(phys_equal b)
      || Option.exists def ~f:(phys_equal b)
  | None -> false

let all_functions ctx =
  List.concat_map (Hashtbl.data ctx.functions) ~f:(List.map ~f:entry_fundecl)

class environment current_function =
  object
    val mutable stack = []

    val mutable variables =
      match current_function with Some f -> f.params | None -> []

    method push = stack <- variables :: stack

    method pop =
      match stack with
      | [] -> failwith "visitor tried to pop root environment"
      | prev :: rest ->
          variables <- prev;
          stack <- rest

    method push_var decl = variables <- decl :: variables

    method var_list =
      List.append variables (List.fold stack ~init:[] ~f:List.append)

    method current_function = current_function

    (* The class of "this". A static method has none. *)
    method current_class =
      match current_function with
      | Some
          {
            class_name = Some name;
            class_index = Some index;
            is_static = false;
            _;
          } ->
          Some (Struct (name, index))
      | _ -> None

    method get_local name =
      List.find variables ~f:(fun v -> String.equal v.name name)
  end

class ivisitor =
  object (self)
    val env_stack = Stack.singleton (new environment None)
    val mutable current_struct_name : string option = None
    method env = Stack.top_exn env_stack

    (* The environments of the current function and of the functions that
       enclose it, innermost first. *)
    method envs = Stack.to_list env_stack
    method current_struct_name = current_struct_name

    method visit_expression (e : expression) =
      match e.node with
      | ConstInt _ -> ()
      | ConstFloat _ -> ()
      | ConstChar _ -> ()
      | ConstString _ -> ()
      | Ident _ -> ()
      | FuncAddr _ -> ()
      | MemberAddr _ -> ()
      | Unary (_, e) -> self#visit_expression e
      | Binary (_, lhs, rhs) ->
          self#visit_expression lhs;
          self#visit_expression rhs
      | Assign (_, lhs, rhs) ->
          self#visit_expression lhs;
          self#visit_expression rhs
      | Seq (a, b) ->
          self#visit_expression a;
          self#visit_expression b
      | Ternary (a, b, c) ->
          self#visit_expression a;
          self#visit_expression b;
          self#visit_expression c
      | Cast (_, obj) | ToInterface obj -> self#visit_expression obj
      | AsCast (obj, ts) ->
          self#visit_expression obj;
          self#visit_type_specifier ts
      | Subscript (arr, i) ->
          self#visit_expression arr;
          self#visit_expression i
      | Member (obj, _, _) -> self#visit_expression obj
      | Call (f, args, _) ->
          self#visit_expression f;
          List.iter args ~f:(Option.iter ~f:self#visit_expression)
      | New t -> self#visit_type_specifier t
      | DummyRef (_, e) -> self#visit_expression e
      | RvalueRef e -> self#visit_expression e
      | This -> ()
      | Null -> ()
      | Lambda f -> self#visit_fundecl f
      | NullCond (root, body) ->
          self#visit_expression root;
          self#visit_expression body
      | ChainRoot -> ()
      | NullCoalesce (a, b) ->
          self#visit_expression a;
          self#visit_expression b
      | ArrayLiteral es -> List.iter es ~f:self#visit_expression
      | Generic (e, args) ->
          self#visit_expression e;
          List.iter args ~f:self#visit_type_specifier
      | CondDecl v -> self#visit_variable v

    method visit_vardecls (ds : vardecls) =
      self#visit_type_specifier ds.typespec;
      List.iter ds.vars ~f:(fun v ->
          (match v.kind with LocalVar -> self#env#push_var v | _ -> ());
          self#visit_variable v)

    method visit_statement (s : statement) =
      match s.node with
      | EmptyStatement -> ()
      | Declarations ds -> self#visit_vardecls ds
      | Expression e -> self#visit_expression e
      | Compound stmts ->
          self#env#push;
          List.iter stmts ~f:self#visit_statement;
          self#env#pop
      | Label _ -> ()
      | If (({ node = CondDecl v; _ } as test), cons, alt) ->
          (* The scope of the variable is the first branch. *)
          self#visit_expression test;
          self#env#push;
          self#env#push_var v;
          self#visit_statement cons;
          self#env#pop;
          self#visit_statement alt
      | If
          ( ({ node = Unary (LogNot, { node = CondDecl v; _ }); _ } as test),
            cons,
            alt ) ->
          (* The scope of the variable is the rest of the enclosing block,
             from the statement. *)
          self#visit_expression test;
          self#env#push_var v;
          self#visit_statement cons;
          self#visit_statement alt
      | If (test, cons, alt) ->
          self#visit_expression test;
          self#visit_statement cons;
          self#visit_statement alt
      | While (test, body) ->
          self#visit_expression test;
          self#visit_statement body
      | DoWhile (test, body) ->
          self#visit_statement body;
          self#visit_expression test
      | For (init, test, inc, body) ->
          (* The for-init declaration is in the enclosing scope. *)
          self#visit_statement init;
          self#env#push;
          Option.iter test ~f:self#visit_expression;
          Option.iter inc ~f:self#visit_expression;
          self#visit_statement body;
          self#env#pop
      | ForEach fe ->
          self#visit_expression fe.container;
          self#env#push;
          self#visit_foreach_variables fe;
          self#visit_statement fe.body;
          self#env#pop
      | Goto _ -> ()
      | Continue -> ()
      | Break -> ()
      | Switch (e, stmts) ->
          self#visit_expression e;
          List.iter stmts ~f:self#visit_statement
      | Case e -> self#visit_expression e
      | Default -> ()
      | Return e -> Option.iter e ~f:self#visit_expression
      | Jump _ -> ()
      | Jumps e -> self#visit_expression e
      | Message _ -> ()
      | RefAssign (a, b) ->
          self#visit_expression a;
          self#visit_expression b
      | ObjSwap (a, b) ->
          self#visit_expression a;
          self#visit_expression b

    (* Declares the variables of a foreach statement. The container has been
       visited. *)
    method visit_foreach_variables (fe : foreach) =
      List.iter (fe.elem :: Option.to_list fe.index) ~f:(fun v ->
          self#env#push_var v;
          self#visit_variable v)

    method visit_variable v =
      self#visit_type_specifier v.type_spec;
      List.iter v.array_dim ~f:self#visit_expression;
      Option.iter v.initval ~f:self#visit_expression

    method visit_fundecl f =
      self#visit_type_specifier f.return;
      List.iter f.params ~f:self#visit_variable;
      Option.iter f.body ~f:(fun body ->
          Stack.push env_stack (new environment (Some f));
          List.iter ~f:self#visit_statement body;
          Stack.pop_exn env_stack |> ignore)

    method visit_declaration d =
      match d with
      | Global ds -> self#visit_vardecls ds
      | GlobalGroup gg -> List.iter gg.vardecls ~f:self#visit_vardecls
      | Function f | FuncTypeDef f | DelegateDef f -> self#visit_fundecl f
      | StructDef s ->
          let prev = current_struct_name in
          current_struct_name <- Some s.name;
          List.iter s.interfaces ~f:self#visit_type_specifier;
          List.iter s.decls ~f:self#visit_struct_declaration;
          current_struct_name <- prev
      | InterfaceDef i ->
          let prev = current_struct_name in
          current_struct_name <- Some i.name;
          List.iter i.decls ~f:self#visit_struct_declaration;
          current_struct_name <- prev
      | Enum enum ->
          let visit_enumval (_, expr) =
            Option.iter expr ~f:self#visit_expression
          in
          List.iter enum.values ~f:visit_enumval

    method visit_struct_declaration d =
      match d with
      | AccessSpecifier _ -> ()
      | MemberDecl ds -> self#visit_vardecls ds
      | Constructor f -> self#visit_fundecl f
      | Destructor f -> self#visit_fundecl f
      | Method f -> self#visit_fundecl f
      | Property p -> self#visit_property p

    method visit_property (p : property) =
      self#visit_type_specifier p.type_spec;
      Option.iter p.backing_field ~f:self#visit_variable;
      List.iter p.accessors ~f:(fun a -> self#visit_fundecl a.func)

    method visit_type_specifier (_t : type_specifier) = ()
    method visit_toplevel decls = List.iter decls ~f:self#visit_declaration
  end

let unary_op_to_string op =
  match op with
  | UPlus -> "+"
  | UMinus -> "-"
  | LogNot -> "!"
  | BitNot -> "~"
  | PreInc -> "++"
  | PreDec -> "--"
  | PostInc -> "++"
  | PostDec -> "--"

let binary_op_to_string op =
  match op with
  | Plus -> "+"
  | Minus -> "-"
  | Times -> "*"
  | Divide -> "/"
  | Modulo -> "%"
  | Equal -> "=="
  | NEqual -> "!="
  | RefEqual -> "==="
  | RefNEqual -> "!=="
  | LT -> "<"
  | GT -> ">"
  | LTE -> "<="
  | GTE -> ">="
  | LogOr -> "||"
  | LogAnd -> "&&"
  | BitOr -> "|"
  | BitXor -> "^"
  | BitAnd -> "&"
  | LShift -> "<<"
  | RShift -> ">>"

let assign_op_to_string op =
  match op with
  | EqAssign | CharAssign -> "="
  | PlusAssign -> "+="
  | MinusAssign -> "-="
  | TimesAssign -> "*="
  | DivideAssign -> "/="
  | ModuloAssign -> "%="
  | OrAssign -> "|="
  | XorAssign -> "^="
  | AndAssign -> "&="
  | LShiftAssign -> "<<="
  | RShiftAssign -> ">>="

let is_numeric = function Int | Bool | LongInt | Float -> true | _ -> false

let rec jaf_type_to_string = function
  | Untyped -> "untyped"
  | Unresolved s -> "Unresolved<" ^ s ^ ">"
  | UnresolvedGeneric (s, args) ->
      sprintf "Unresolved<%s<%s>>" s
        (String.concat ~sep:", " (List.map ~f:jaf_type_to_string args))
  | Void -> "void"
  | Int -> "int"
  | LongInt -> "lint"
  | Bool -> "bool"
  | Float -> "float"
  | String -> "string"
  | Struct (s, _)
  | EnumType (s, _)
  | FuncType (Some (s, _))
  | Delegate (Some (s, _)) ->
      s
  | IFace (s, _) -> "ref " ^ s
  | Option t -> "option<" ^ jaf_type_to_string t ^ ">"
  | FuncType None -> "unknown_functype"
  | Delegate None -> "unknown_delegate"
  | Ref t -> "ref " ^ jaf_type_to_string t
  | Array _ as a -> (
      match array_base_and_rank a with
      | t, 1 -> "array@" ^ jaf_type_to_string t
      | t, rank -> sprintf "array@%s@%d" (jaf_type_to_string t) rank)
  | VarRef t -> "varref<" ^ jaf_type_to_string t ^ ">"
  | HLLParam -> "hll_param"
  | HLLFunc -> "hll_func"
  | IMainSystem -> "IMainSystem"
  | NullType -> "null"
  | TyFunction (args, ret) | TyMethod (args, ret) ->
      sprintf "%s(%s)" (jaf_type_to_string ret)
        (String.concat ~sep:", " (List.map ~f:jaf_type_to_string args))
  | MemberPtr (s, t) -> s ^ "::" ^ jaf_type_to_string t
  | TypeUnion (a, b) ->
      sprintf "(%s | %s)" (jaf_type_to_string a) (jaf_type_to_string b)

let rec expr_to_string (e : expression) =
  let arglist_to_string args =
    let arg_to_string = Option.value_map ~default:"" ~f:expr_to_string in
    "(" ^ String.concat ~sep:", " (List.map ~f:arg_to_string args) ^ ")"
  in
  match e.node with
  | ConstInt i -> Int.to_string i
  | ConstFloat f -> Float.to_string f
  | ConstChar s -> sprintf "'%s'" s
  | ConstString s -> sprintf "\"%s\"" s
  | Ident (s, _) -> s
  | FuncAddr (s, _) -> "&" ^ s
  | MemberAddr (sname, v) -> sprintf "&%s::%s" sname v.name
  | Unary (op, e) -> (
      match op with
      | PostInc | PostDec -> expr_to_string e ^ unary_op_to_string op
      | _ -> unary_op_to_string op ^ expr_to_string e)
  | Binary (op, a, b) ->
      sprintf "%s %s %s" (expr_to_string a) (binary_op_to_string op)
        (expr_to_string b)
  | Assign (op, a, b) ->
      sprintf "%s %s %s" (expr_to_string a) (assign_op_to_string op)
        (expr_to_string b)
  | Seq (a, b) -> sprintf "%s, %s" (expr_to_string a) (expr_to_string b)
  | Ternary (a, b, c) ->
      sprintf "%s ? %s : %s" (expr_to_string a) (expr_to_string b)
        (expr_to_string c)
  | Cast (t, e) -> sprintf "(%s)%s" (jaf_type_to_string t) (expr_to_string e)
  | AsCast (e, ts) ->
      sprintf "%s as %s" (expr_to_string e) (jaf_type_to_string ts.ty)
  | ToInterface e -> expr_to_string e
  | Subscript (e, i) -> sprintf "%s[%s]" (expr_to_string e) (expr_to_string i)
  | Member (e, s, _) -> sprintf "%s.%s" (expr_to_string e) s
  | Call (f, args, _) ->
      sprintf "%s%s" (expr_to_string f) (arglist_to_string args)
  | New ts -> sprintf "new %s" (jaf_type_to_string ts.ty)
  | DummyRef (_, e) -> expr_to_string e
  | RvalueRef e -> expr_to_string e
  | This -> "this"
  | Null -> "NULL"
  | Lambda _ -> "lambda" (* FIXME *)
  | NullCond (root, body) -> chain_to_string (expr_to_string root ^ "?") body
  | ChainRoot -> ""
  | NullCoalesce (a, b) ->
      sprintf "%s ?? %s" (expr_to_string a) (expr_to_string b)
  | ArrayLiteral es ->
      sprintf "[%s]" (String.concat ~sep:", " (List.map ~f:expr_to_string es))
  | Generic (e, args) ->
      sprintf "%s<%s>" (expr_to_string e)
        (String.concat ~sep:", "
           (List.map args ~f:(fun t -> jaf_type_to_string t.ty)))
  | CondDecl v -> (
      match v.initval with
      | Some { node = AsCast (e, _); _ } ->
          sprintf "%s is %s %s" (expr_to_string e)
            (jaf_type_to_string v.type_spec.ty)
            v.name
      | _ -> v.name)

(* The text of the chain [body] whose root has the text [root]. *)
and chain_to_string root (body : expression) =
  let rec subst (e : expression) =
    match e.node with
    | ChainRoot -> make_expr (Ident (root, UnresolvedIdent))
    | Member (obj, name, m) -> { e with node = Member (subst obj, name, m) }
    | Subscript (obj, i) -> { e with node = Subscript (subst obj, i) }
    | Call (f, args, c) -> { e with node = Call (subst f, args, c) }
    | Generic (obj, args) -> { e with node = Generic (subst obj, args) }
    | _ -> e
  in
  expr_to_string (subst body)

let rec stmt_to_string (stmt : statement) =
  match stmt.node with
  | EmptyStatement -> ";"
  | Declarations ds -> vardecls_to_string ds
  | Expression e -> expr_to_string e ^ ";"
  | Compound stmts ->
      stmts |> List.map ~f:stmt_to_string |> List.fold ~init:"" ~f:( ^ )
  | Label label -> sprintf "%s:" label
  | If (test, body, alt) ->
      let s_test = expr_to_string test in
      let s_body = stmt_to_string body in
      let s_alt = stmt_to_string alt in
      sprintf "if (%s) %s else %s" s_test s_body s_alt
  | While (test, body) ->
      sprintf "while (%s) %s" (expr_to_string test) (stmt_to_string body)
  | DoWhile (test, body) ->
      sprintf "do %s while (%s);" (stmt_to_string body) (expr_to_string test)
  | For (init, test, inc, body) ->
      let expr_opt_to_string = Option.value_map ~default:"" ~f:expr_to_string in
      let s_init = stmt_to_string init in
      let s_test = expr_opt_to_string test in
      let s_body = stmt_to_string body in
      let s_inc = expr_opt_to_string inc in
      sprintf "for (%s %s %s) %s" s_init s_test s_inc s_body
  | ForEach fe ->
      sprintf "%s (%s%s : %s) %s"
        (if fe.reverse then "foreach_r" else "foreach")
        fe.elem.name
        (Option.value_map fe.index ~default:"" ~f:(fun v -> ", " ^ v.name))
        (expr_to_string fe.container)
        (stmt_to_string fe.body)
  | Goto label -> sprintf "goto %s;" label
  | Continue -> "continue;"
  | Break -> "break;"
  | Switch (expr, body) ->
      let s_expr = expr_to_string expr in
      let s_body =
        body |> List.map ~f:stmt_to_string |> List.fold ~init:"" ~f:( ^ )
      in
      sprintf "switch (%s) { %s }" s_expr s_body
  | Case expr -> sprintf "case %s:" (expr_to_string expr)
  | Default -> "default:"
  | Return None -> "return;"
  | Return (Some e) -> sprintf "return %s;" (expr_to_string e)
  | Jump func -> sprintf "jump %s;" func
  | Jumps e -> sprintf "jumps %s;" (expr_to_string e)
  | Message msg -> sprintf "'%s'" msg
  | RefAssign (dst, src) ->
      sprintf "%s <- %s;" (expr_to_string dst) (expr_to_string src)
  | ObjSwap (a, b) -> sprintf "%s <=> %s;" (expr_to_string a) (expr_to_string b)

and var_to_string' d =
  let dim_iter l r = l ^ sprintf "[%s]" (expr_to_string r) in
  let dims = List.fold d.array_dim ~init:"" ~f:dim_iter in
  let init =
    match d.initval with
    | None -> ""
    | Some e -> sprintf " = %s" (expr_to_string e)
  in
  sprintf "%s %s%s%s" (jaf_type_to_string d.type_spec.ty) dims d.name init

and var_to_string d =
  let t = jaf_type_to_string d.type_spec.ty in
  sprintf "%s %s;" t (var_to_string' d)

and vardecls_to_string (decls : vardecls) =
  let vars = List.map decls.vars ~f:var_to_string' |> String.concat ~sep:", " in
  sprintf "%s %s" (jaf_type_to_string decls.typespec.ty) vars

let params_to_string = function
  | [] -> "()"
  | p :: ps ->
      let rec loop result = function
        | [] -> result
        | p :: ps -> loop (sprintf "%s, %s" result (var_to_string' p)) ps
      in
      sprintf "(%s)" (loop (var_to_string' p) ps)

let body_to_string = function
  | None -> ";"
  | Some block ->
      List.fold (List.map block ~f:stmt_to_string) ~init:"" ~f:( ^ )
      |> sprintf " { %s }"

let sdecl_to_string = function
  | AccessSpecifier Public -> "public:"
  | AccessSpecifier Private -> "private:"
  | MemberDecl ds -> vardecls_to_string ds
  | Constructor d ->
      let params = params_to_string d.params in
      let body = body_to_string d.body in
      sprintf "%s%s%s" d.name params body
  | Destructor d ->
      let params = params_to_string d.params in
      let body = body_to_string d.body in
      sprintf "~%s%s%s" d.name params body
  | Method d ->
      let return = jaf_type_to_string d.return.ty in
      let params = params_to_string d.params in
      let body = body_to_string d.body in
      sprintf "%s %s%s%s" return d.name params body
  | Property p ->
      let accessor (a : accessor) =
        let name = accessor_kind_to_string a.kind in
        if a.is_auto then name ^ ";" else name ^ body_to_string a.func.body
      in
      sprintf "%s%s %s { %s }"
        (if p.is_event then "event " else "")
        (jaf_type_to_string p.type_spec.ty)
        p.name
        (String.concat ~sep:" " (List.map p.accessors ~f:accessor))

let decl_to_string d =
  match d with
  | Global ds -> vardecls_to_string ds
  | GlobalGroup gg ->
      let body =
        List.fold (List.map gg.vardecls ~f:vardecls_to_string) ~init:"" ~f:( ^ )
      in
      sprintf "globalgroup %s { %s }" gg.name body
  | Function d ->
      let return = jaf_type_to_string d.return.ty in
      let params = params_to_string d.params in
      let body = body_to_string d.body in
      sprintf "%s %s%s%s" return d.name params body
  | FuncTypeDef d ->
      let return = jaf_type_to_string d.return.ty in
      let params = params_to_string d.params in
      sprintf "functype %s %s%s;" return d.name params
  | DelegateDef d ->
      let return = jaf_type_to_string d.return.ty in
      let params = params_to_string d.params in
      sprintf "delegate %s %s%s;" return d.name params
  | StructDef d ->
      let body =
        List.fold (List.map d.decls ~f:sdecl_to_string) ~init:"" ~f:( ^ )
      in
      sprintf "%s %s { %s };"
        (if d.is_class then "class" else "struct")
        d.name body
  | InterfaceDef d ->
      let body =
        List.fold (List.map d.decls ~f:sdecl_to_string) ~init:"" ~f:( ^ )
      in
      sprintf "interface %s { %s };" d.name body
  | Enum d ->
      let enumval_to_string = function
        | s, None -> s
        | s, Some e -> sprintf "%s = %s" s (expr_to_string e)
      in
      let enumvals_fold l r = l ^ ", " ^ r in
      let body =
        List.fold
          (List.map d.values ~f:enumval_to_string)
          ~init:"" ~f:enumvals_fold
      in
      let name = match d.name with None -> "" | Some s -> s ^ " " in
      sprintf "enum %s{ %s };" name body

let ast_to_string = function
  | ASTExpression e -> expr_to_string e
  | ASTStatement s -> stmt_to_string s
  | ASTVariable v -> var_to_string v
  | ASTDeclaration d -> decl_to_string d
  | ASTStructDecl d -> sdecl_to_string d
  | ASTType t -> jaf_type_to_string t.ty

let rec jaf_to_ain_type = function
  | Untyped -> failwith "tried to convert Untyped to ain data type"
  | Unresolved s | UnresolvedGeneric (s, _) ->
      failwith ("tried to convert Unresolved to ain data type: " ^ s)
  | Void -> Ain.Type.Void
  | Int -> Ain.Type.Int
  | LongInt -> Ain.Type.LongInt
  | Bool -> Ain.Type.Bool
  | Float -> Ain.Type.Float
  | String -> Ain.Type.String
  | Struct (_, i) -> Ain.Type.Struct i
  | IFace (_, i) -> Ain.Type.IFace i
  | EnumType (_, i) -> Ain.Type.Enum i
  | Option (EnumType (_, i)) -> Ain.Type.Option (Ain.Type.Enum2 i)
  | Option t -> Ain.Type.Option (jaf_to_ain_type t)
  | Array t -> Ain.Type.Array (jaf_to_ain_type t)
  | Ref t -> Ain.Type.Ref (jaf_to_ain_type t)
  | VarRef t -> Ain.Type.VarRef (jaf_to_ain_type t)
  | HLLParam -> Ain.Type.HLLParam
  | HLLFunc -> Ain.Type.HLLFunc
  | Delegate (Some (_, i)) -> Ain.Type.Delegate i
  | Delegate None -> Ain.Type.Delegate (-1)
  | FuncType (Some (_, i)) -> Ain.Type.FuncType i
  | FuncType None -> Ain.Type.FuncType (-1)
  | IMainSystem -> Ain.Type.IMainSystem
  | NullType -> Ain.Type.NullType
  | TyFunction _ -> Ain.Type.Function
  | TyMethod _ -> Ain.Type.Method
  | MemberPtr _ -> Ain.Type.Int (* slot number *)
  | TypeUnion _ -> failwith "tried to convert TypeUnion to ain data type"

let create_context ?(constants : variable list = []) ain =
  let globals = Hashtbl.create (module String) in
  List.iter constants ~f:(fun v -> Hashtbl.add_exn globals ~key:v.name ~data:v);
  {
    ain;
    version = (Ain.version ain * 100) + Ain.minor_version ain;
    globals;
    structs = Hashtbl.create (module String);
    struct_numbers = new_numbering ();
    functype_numbers = new_numbering ();
    delegate_numbers = new_numbering ();
    enum_numbers = new_numbering ();
    enums = Hashtbl.create (module String);
    functions = Hashtbl.create (module String);
    functypes = Hashtbl.create (module String);
    delegates = Hashtbl.create (module String);
    libraries = Hashtbl.create (module String);
    templates =
      {
        classes = Hashtbl.create (module String);
        class_methods = Hashtbl.create (module String);
        delegates = Hashtbl.create (module String);
        function_templates = Hashtbl.create (module String);
        pending = Queue.create ();
        type_instances = Hashtbl.create (module String);
        function_instances = Hashtbl.create (module String);
      };
  }
