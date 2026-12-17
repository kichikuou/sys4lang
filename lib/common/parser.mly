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

(* Expect the following menhir warnings when compiling this grammar:
 *
 *  Warning: one state has shift/reduce conflicts.
 *  Warning: one state has reduce/reduce conflicts.
 *  Warning: 2 shift/reduce conflicts were arbitrarily resolved.
 *  Warning: 8 reduce/reduce conflicts were arbitrarily resolved.
 *)
%{

open Jaf

let implicit_void pos = { ty = Void; location = (pos, pos) }

let stmt loc ast =
  { node=ast; delete_vars=[]; loc }

type varinit = {
  name: string;
  loc: location;
  dims: expression list;
  initval: expression option;
}

let vardecl ?save_name kind is_const type_spec vi =
  {
    name = vi.name;
    location = vi.loc;
    array_dim = List.rev vi.dims;
    is_const;
    is_private = false;
    kind;
    type_spec;
    initval = vi.initval;
    index = None;
    save_name;
    is_cast_var = false;
  }

let vardecls ?save_name kind is_const type_spec var_list =
  let vars = List.map (vardecl ?save_name kind is_const type_spec) var_list in
  match is_const, type_spec.ty with
  | true, Int ->
    (* If initval is omitted, set it to 0 (for the first constant) or the
       previous value + 1 (for subsequent constants). *)
    Base.List.folding_map vars ~init:(make_expr (ConstInt 0), 0) ~f:(fun (base, delta) v ->
        match v.initval with
        | Some e -> ((e, 1), v)
        | None ->
            let value = make_expr (Binary (Plus, base, make_expr (ConstInt delta))) in
            ((base, delta + 1), { v with initval = Some value }))
  | _ -> vars

let func ?(is_lambda = false) ?(is_static = false) ?(type_params = [])
    ?(class_type_params = []) loc typespec name (params : variable list) body =
  (* XXX: hack for `functype name(void)` *)
  let plist =
    match params with
    | [{ type_spec = { ty = Void; _ }; _ }] -> []
    | _ -> params
  in
  {
    name;
    loc;
    return = typespec;
    params = plist;
    body;
    is_label = false;
    is_lambda;
    is_static;
    type_params;
    class_type_params;
    is_private = false;
    index = None;
    class_name = None;
    class_index = None;
  }

let rec multidim_array dims t =
  if dims <= 0 then t else multidim_array (dims - 1) (Array t)

let types_of (specs : type_specifier list) =
  List.map (fun (t : type_specifier) -> t.ty) specs

let generic_type (name, args) = UnresolvedGeneric (name, types_of args)

(* The declaration of type parameters has the form of type arguments. *)
let type_params (args : type_specifier list) =
  List.map
    (fun (t : type_specifier) ->
      match t.ty with
      | Unresolved name when not (String.contains name ':') -> name
      | _ -> CompileError.raise "invalid type parameter" t.location)
    args

(* The name of a function in its definition. [class_params] are the type
   arguments of the class in the name, and [params] are those of the last
   component. *)
type funcname = {
  qname : string;
  params : type_specifier list;
  class_params : type_specifier list;
}

let qualify loc prefix ?(args = []) f =
  if args <> [] && f.class_params <> [] then
    CompileError.raise "invalid function name" loc;
  {
    f with
    qname = prefix ^ "::" ^ f.qname;
    class_params = (if args <> [] then args else f.class_params);
  }

let named_func ?is_static loc typespec f params body =
  func ?is_static ~type_params:(type_params f.params)
    ~class_type_params:(type_params f.class_params)
    loc typespec f.qname params body

let save_name_of_attributes attrs =
  List.fold_left
    (fun _ (name, value, loc) ->
      if String.equal name "save_name" then Some value
      else CompileError.raise ("unknown attribute: " ^ name) loc)
    None attrs

(* Applies the postfix element [f] to [e]. An element that follows a "?."
   chain belongs to the chain. *)
let postfix loc (e : expression) f =
  match e.node with
  | NullCond (root, body) ->
      make_expr ~loc (NullCond (root, make_expr ~loc (f body)))
  | _ -> make_expr ~loc (f e)

let null_cond loc root f =
  make_expr ~loc
    (NullCond (root, make_expr ~loc (f (make_expr ~loc:root.loc ChainRoot))))

(* A variable that holds the cast T(e) of an interface reference: the
   variable of "var name = T(e)" or of "e is T name". Its type specifier is T,
   at [type_loc]. *)
let cast_var type_loc t name loc (init : expression) =
  let v =
    vardecl LocalVar false
      { ty = Unresolved t; location = type_loc }
      { name; loc; dims = []; initval = Some init }
  in
  { v with is_cast_var = true }

(* The variable of "var name = T(e)". *)
let var_decl keyword_loc name loc (init : expression) =
  match init.node with
  | Call ({ node = Ident (t, _); _ }, [ Some _ ], _) ->
      cast_var keyword_loc t name loc init
  | _ ->
      CompileError.raise
        (Printf.sprintf "The initializer of var %s must be a cast T(e)." name)
        init.loc

(* The condition "e is T name". Its variable holds the cast T(e). *)
let is_pattern loc (e : expression) t t_loc name name_loc =
  let cast =
    make_expr ~loc:(fst e.loc, snd t_loc)
      (Call
         ( make_expr ~loc:t_loc (Ident (t, UnresolvedIdent)),
           [ Some e ],
           UnresolvedCall ))
  in
  make_expr ~loc (CondDecl (cast_var t_loc t name name_loc cast))

let foreach_var loc name =
  vardecl LocalVar false
    { ty = Untyped; location = loc }
    { name; loc; dims = []; initval = None }

let accessor_kind name loc =
  match name with
  | "get" -> Get
  | "set" -> Set
  | "add" -> Add
  | "remove" -> Remove
  | "preset" -> Preset
  | "postset" -> Postset
  | "post" -> Post
  | _ -> CompileError.raise ("invalid accessor: " ^ name) loc

(* An accessor or a hook of a property of the type [type_spec]. The accessor
   has the type of the property as it is written, in type specifiers of its
   own: "get" returns it, and "set", "add" and "remove" take it as the
   parameter "value". The hooks "preset" and "postset" take the location of a
   value, as the parameter "newValue" or "oldValue". *)
let accessor (type_spec : type_specifier) prop_name kind body loc =
  let own_type () = { type_spec with ty = type_spec.ty } in
  let void = implicit_void (fst loc) in
  let hook_param name =
    let ty = match type_spec.ty with Ref t -> t | t -> t in
    vardecl Parameter false
      { type_spec with ty = VarRef ty }
      { name; loc; dims = []; initval = None }
  in
  let return, params =
    match kind with
    | Get -> (own_type (), [])
    | Set | Add | Remove ->
        ( void,
          [
            vardecl Parameter false (own_type ())
              { name = "value"; loc; dims = []; initval = None };
          ] )
    | Preset -> (void, [ hook_param "newValue" ])
    | Postset -> (void, [ hook_param "oldValue" ])
    | Post -> (void, [])
  in
  {
    kind;
    func =
      func loc return
        (prop_name ^ "::" ^ accessor_kind_to_string kind)
        params body;
    is_auto = Option.is_none body;
  }

let is_hook (a : accessor) = match a.kind with Preset | Postset | Post -> true | _ -> false

(* A property or an event of a class. It is auto-implemented, and has a
   backing field, if no accessor has a body. An event with a post hook has
   add and remove accessors even if the source omits them. *)
let property loc ?save_name ?initval ~is_event type_spec name accessors =
  let accessors =
    List.map (fun (kind, body, loc) -> accessor type_spec name kind body loc) accessors
  in
  let has kind = List.exists (fun (a : accessor) -> a.kind = kind) accessors in
  let implied =
    if is_event && has Post then
      List.filter_map
        (fun kind -> if has kind then None else Some (accessor type_spec name kind None loc))
        [ Add; Remove ]
    else []
  in
  let accessors = implied @ accessors in
  let is_auto = List.for_all (fun (a : accessor) -> is_hook a || a.is_auto) accessors in
  let backing_field =
    if is_auto then
      Some
        (vardecl ?save_name ClassVar false type_spec
           { name = "<" ^ name ^ ">"; loc; dims = []; initval })
    else (
      Option.iter
        (fun (e : expression) ->
          CompileError.raise
            "initializer of a property with accessor bodies" e.loc)
        initval;
      if save_name <> None then
        CompileError.raise "save_name of a property with accessor bodies" loc;
      None)
  in
  { name; is_event; type_spec; accessors; backing_field; is_private = false; loc }

(* A property or an event of an interface. It has no backing field. An event
   stands for its add and remove accessors. *)
let interface_property loc ~is_event type_spec name accessors =
  let accessors =
    if is_event then [ (Add, None, loc); (Remove, None, loc) ] else accessors
  in
  {
    name;
    is_event;
    type_spec;
    accessors =
      List.map (fun (kind, body, loc) -> accessor type_spec name kind body loc) accessors;
    backing_field = None;
    is_private = false;
    loc;
  }

%}

%token <int> I_CONSTANT
%token <float> F_CONSTANT
%token <string> C_CONSTANT
%token <string> S_CONSTANT
%token <string> IDENTIFIER
/* arithmetic */
%token PLUS MINUS TIMES DIV MOD
/* bitwise */
%token LSHIFT RSHIFT BITAND BITOR BITXOR
/* logic/comparison */
%token AND OR LT GT LTE GTE EQUAL NEQUAL REF_EQUAL REF_NEQUAL
/* unary */
%token INC DEC BITNOT LOGNOT
/* assignment */
%token ASSIGN PLUSASSIGN MINUSASSIGN TIMESASSIGN DIVIDEASSIGN MODULOASSIGN
%token ORASSIGN XORASSIGN ANDASSIGN LSHIFTASSIGN RSHIFTASSIGN REFASSIGN
%token SWAP
/* delimiters */
%token LPAREN RPAREN RBRACKET LBRACKET LBRACE RBRACE
%token QUESTION COLON COCO SEMICOLON AT COMMA DOT HASH FATARROW QDOT QQ
/* types */
%token VOID INT LINT FLOAT BOOL STRING HLL_PARAM HLL_FUNC
/* keywords */
%token IF ELSE WHILE DO FOR SWITCH CASE DEFAULT NULL THIS NEW
%token GOTO CONTINUE BREAK RETURN JUMP JUMPS ASSERT
%token CONST REF ARRAY FUNCTYPE DELEGATE STRUCT CLASS PRIVATE PUBLIC ENUM
%token FILE_MACRO LINE_MACRO DATE_MACRO TIME_MACRO GLOBALGROUP UNKNOWN_FUNCTYPE
%token UNKNOWN_DELEGATE
%token FOREACH FOREACH_R EVENT STATIC INTERFACE IMPLEMENTS IS VAR
/* an identifier and the '<' that immediately follows it */
%token <string> GENERIC_IDENTIFIER

%token EOF

%nonassoc IFX
%nonassoc ELSE

%start jaf
%type <declaration list> jaf

%start hll
%type <declaration list> hll

%start expression_eof
%type <expression> expression_eof

%%

jaf
  : external_declaration* EOF { $1 }
  ;

hll
  : hll_declaration* EOF { $1 }
  ;

expression_eof
  : expression EOF { $1 }
  ;

qualified_name
  : IDENTIFIER { $1 }
  | IDENTIFIER COCO qualified_name { $1 ^ "::" ^ $3 }
  ;

(* A name whose last component has type arguments. *)
generic_name
  : GENERIC_IDENTIFIER type_arguments { ($1, $2) }
  | IDENTIFIER COCO generic_name { ($1 ^ "::" ^ fst $3, snd $3) }
  ;

type_arguments
  : separated_nonempty_list(COMMA, declaration_specifiers) GT { $1 }
  ;

qualified_funcname
  : method_name { $1 }
  | BITNOT IDENTIFIER { { qname = "~" ^ $2; params = []; class_params = [] } }
  | IDENTIFIER COCO qualified_funcname { qualify $sloc $1 $3 }
  | GENERIC_IDENTIFIER type_arguments COCO qualified_funcname
    { qualify $sloc $1 ~args:$2 $4 }
  ;

method_name
  : IDENTIFIER { { qname = $1; params = []; class_params = [] } }
  | GENERIC_IDENTIFIER type_arguments
    { { qname = $1; params = $2; class_params = [] } }
  ;

primary_expression
  : qualified_name { make_expr ~loc:$sloc (Ident ($1, UnresolvedIdent)) }
  | generic_name
    { let name, args = $1 in
      make_expr ~loc:$sloc
        (Generic (make_expr ~loc:$sloc (Ident (name, UnresolvedIdent)), args)) }
  | LBRACKET separated_list(COMMA, assign_expression) RBRACKET
    { make_expr ~loc:$sloc (ArrayLiteral $2) }
  | BITAND qualified_name { make_expr ~loc:$sloc (FuncAddr ($2, None)) }
  | THIS { make_expr ~loc:$sloc This }
  | NULL { make_expr ~loc:$sloc Null }
  | constant { make_expr ~loc:$sloc $1 }
  | string { make_expr ~loc:$sloc $1 }
  | LPAREN expression RPAREN { {$2 with loc=$sloc} }
  | parameter_list(init_declarator(IDENTIFIER)) FATARROW declaration_specifiers block
    { make_expr ~loc:$sloc (Lambda (func ~is_lambda:true $sloc $3 "<lambda>" $1 (Some $4))) }
  ;

(* Due to the way menhir handles reduce/reduce conflicts, the generation rule
 * for message_statement needs to be placed before the constant rule so that
 * C_CONSTANT at the statement level is treated as a message rather than a
 * character constant. *)
message_statement
  : C_CONSTANT { Message $1 }
  ;

constant
  : I_CONSTANT { ConstInt ($1) }
  | C_CONSTANT { ConstChar ($1) }
  | F_CONSTANT { ConstFloat ($1) }
  (* E_CONSTANT *)
  ;

string
  : S_CONSTANT { ConstString ($1) }
  | FILE_MACRO { ConstString $startpos.Lexing.pos_fname }
  | LINE_MACRO { ConstString (Int.to_string $startpos.Lexing.pos_lnum) }
  (* FUNC_MACRO *)
  | DATE_MACRO {
      let tm = Unix.localtime (Unix.time ()) in
      ConstString (Printf.sprintf "%04d/%02d/%02d" (tm.tm_year + 1900) (tm.tm_mon + 1) tm.tm_mday)
    }
  | TIME_MACRO {
      let tm = Unix.localtime (Unix.time ()) in
      ConstString (Printf.sprintf "%02d:%02d:%02d" tm.tm_hour tm.tm_min tm.tm_sec)
    }
  ;

postfix_expression
  : primary_expression { $1 }
  | postfix_expression LBRACKET expression RBRACKET
    { postfix $sloc $1 (fun e -> Subscript (e, $3)) }
  | primitive_type_specifier LPAREN expression RPAREN { make_expr ~loc:$sloc (Cast ($1, $3)) }
  | postfix_expression arglist
    { postfix $sloc $1 (fun e -> Call (e, $2, UnresolvedCall)) }
  | NEW qualified_name { make_expr ~loc:$sloc (New { ty = Unresolved $2; location = $loc($2) }) }
  | NEW generic_name
    { make_expr ~loc:$sloc (New { ty = generic_type $2; location = $loc($2) }) }
  | postfix_expression DOT IDENTIFIER
    { postfix $sloc $1 (fun e -> Member (e, $3, UnresolvedMember)) }
  | postfix_expression DOT GENERIC_IDENTIFIER type_arguments
    { postfix $sloc $1 (fun e ->
          Generic
            ( make_expr ~loc:($startpos, $endpos($3))
                (Member (e, $3, UnresolvedMember)),
              $4 )) }
  | postfix_expression QDOT IDENTIFIER
    { null_cond $sloc $1 (fun root -> Member (root, $3, UnresolvedMember)) }
  | postfix_expression INC { make_expr ~loc:$sloc (Unary (PostInc, $1)) }
  | postfix_expression DEC { make_expr ~loc:$sloc (Unary (PostDec, $1)) }
  ;

arglist
  : LPAREN separated_nonempty_list(COMMA, option(assign_expression)) RPAREN
    { match $2 with [None] -> [] | _ -> $2 }

unary_expression
  : postfix_expression { $1 }
  | INC unary_expression { make_expr ~loc:$sloc (Unary (PreInc, $2)) }
  | DEC unary_expression { make_expr ~loc:$sloc (Unary (PreDec, $2)) }
  | unary_operator unary_expression { make_expr ~loc:$sloc (Unary ($1, $2)) }
  ;

%inline unary_operator
  : PLUS { UPlus }
  | MINUS { UMinus }
  | BITNOT { BitNot }
  | LOGNOT { LogNot }
  ;

mul_expression
  : unary_expression { $1 }
  | mul_expression TIMES unary_expression { make_expr ~loc:$sloc (Binary (Times, $1, $3)) }
  | mul_expression DIV unary_expression { make_expr ~loc:$sloc (Binary (Divide, $1, $3)) }
  | mul_expression MOD unary_expression { make_expr ~loc:$sloc (Binary (Modulo, $1, $3)) }
  ;

add_expression
  : mul_expression { $1 }
  | add_expression PLUS mul_expression { make_expr ~loc:$sloc (Binary (Plus, $1, $3)) }
  | add_expression MINUS mul_expression { make_expr ~loc:$sloc (Binary (Minus, $1, $3)) }
  ;

shift_expression
  : add_expression { $1 }
  | shift_expression LSHIFT add_expression { make_expr ~loc:$sloc (Binary (LShift, $1, $3)) }
  | shift_expression RSHIFT add_expression { make_expr ~loc:$sloc (Binary (RShift, $1, $3)) }
  ;

rel_expression
  : shift_expression { $1 }
  | rel_expression LT shift_expression { make_expr ~loc:$sloc (Binary (LT, $1, $3)) }
  | rel_expression GT shift_expression { make_expr ~loc:$sloc (Binary (GT, $1, $3)) }
  | rel_expression LTE shift_expression { make_expr ~loc:$sloc (Binary (LTE, $1, $3)) }
  | rel_expression GTE shift_expression { make_expr ~loc:$sloc (Binary (GTE, $1, $3)) }
  ;

eql_expression
  : rel_expression { $1 }
  | eql_expression EQUAL rel_expression { make_expr ~loc:$sloc (Binary (Equal, $1, $3)) }
  | eql_expression NEQUAL rel_expression { make_expr ~loc:$sloc (Binary (NEqual, $1, $3)) }
  | eql_expression REF_EQUAL rel_expression { make_expr ~loc:$sloc (Binary (RefEqual, $1, $3)) }
  | eql_expression REF_NEQUAL rel_expression { make_expr ~loc:$sloc (Binary (RefNEqual, $1, $3)) }
  ;

and_expression
  : eql_expression { $1 }
  | and_expression BITAND eql_expression { make_expr ~loc:$sloc (Binary (BitAnd, $1, $3)) }
  ;

xor_expression
  : and_expression { $1 }
  | xor_expression BITXOR and_expression { make_expr ~loc:$sloc (Binary (BitXor, $1, $3)) }
  ;

ior_expression
  : xor_expression { $1 }
  | ior_expression BITOR xor_expression { make_expr ~loc:$sloc (Binary (BitOr, $1, $3)) }
  ;

logand_expression
  : ior_expression { $1 }
  | logand_expression AND ior_expression { make_expr ~loc:$sloc (Binary (LogAnd, $1, $3)) }
  ;

logor_expression
  : logand_expression { $1 }
  | logor_expression OR logand_expression { make_expr ~loc:$sloc (Binary (LogOr, $1, $3)) }
  ;

cond_expression
  : logor_expression { $1 }
  | logor_expression QUESTION expression COLON cond_expression { make_expr ~loc:$sloc (Ternary ($1, $3, $5)) }
  | logor_expression QQ cond_expression { make_expr ~loc:$sloc (NullCoalesce ($1, $3)) }
  ;

assign_expression
  : cond_expression { $1 }
  | unary_expression assign_operator assign_expression { make_expr ~loc:$sloc (Assign ($2, $1, $3)) }
  ;

assign_operator
  : ASSIGN       { EqAssign }
  | PLUSASSIGN   { PlusAssign }
  | MINUSASSIGN  { MinusAssign }
  | TIMESASSIGN  { TimesAssign }
  | DIVIDEASSIGN { DivideAssign }
  | MODULOASSIGN { ModuloAssign }
  | ORASSIGN     { OrAssign }
  | XORASSIGN    { XorAssign }
  | ANDASSIGN    { AndAssign }
  | LSHIFTASSIGN { LShiftAssign }
  | RSHIFTASSIGN { RShiftAssign }
  ;

expression
  : assign_expression { $1 }
  | expression COMMA assign_expression { make_expr ~loc:$sloc (Seq ($1, $3)) }
  ;

constant_expression
  : cond_expression { $1 }
  ;

primitive_type_specifier
  : VOID         { Void }
  | INT          { Int }
  | LINT         { LongInt }
  | FLOAT        { Float }
  | BOOL         { Bool }
  | STRING       { String }
  | STRUCT       { Struct("struct", -1) }
  | HLL_PARAM    { HLLParam }
  | HLL_FUNC     { HLLFunc }
  | UNKNOWN_FUNCTYPE { FuncType None }
  | UNKNOWN_DELEGATE { Delegate None }
  ;

atomic_type_specifier
  : primitive_type_specifier { $1 }
  | qualified_name { Unresolved $1 }
  | generic_name { generic_type $1 }

type_specifier
  : atomic_type_specifier { $1 }
  | ARRAY AT atomic_type_specifier AT I_CONSTANT { multidim_array $5 $3 }
  | ARRAY AT atomic_type_specifier { Array $3 }
  | ARRAY LT declaration_specifiers GT { Array ($3 : type_specifier).ty }
  | ARRAY { Array Void }

statement
  : declaration_statement { stmt $sloc $1 }
  | label_statement { stmt $sloc $1 }
  | switch_statement { stmt $sloc $1 }
  | compound_statement { stmt $sloc $1 }
  | expression_statement { stmt $sloc $1 }
  | selection_statement { stmt $sloc $1 }
  | iteration_statement { stmt $sloc $1 }
  | jump_statement { stmt $sloc $1 }
  | message_statement { stmt $sloc $1 }
  | rassign_statement { stmt $sloc $1 }
  | objswap_statement { stmt $sloc $1 }
  | assert_statement { stmt $sloc $1 }
  ;

switch_statement
  : CASE constant_expression COLON { Case $2 }
  | DEFAULT COLON { Default }
  ;

declaration_statement
  : declaration(IDENTIFIER) { Declarations $1 }
  | VAR IDENTIFIER ASSIGN assign_expression SEMICOLON
    { let var = var_decl $loc($1) $2 ($startpos($2), $endpos($4)) $4 in
      Declarations { decl_loc = $sloc; typespec = var.type_spec; is_const_decls = false; vars = [ var ] } }

label_statement
  : IDENTIFIER COLON { Label $1 }
  ;

compound_statement
  : block { match $1 with [] -> EmptyStatement | _ -> Compound $1 }
  ;

block
  : LBRACE nonempty_list(statement) RBRACE { $2 }
  | LBRACE RBRACE { [] }
  ;

expression_statement
  : SEMICOLON { EmptyStatement }
  | expression SEMICOLON { Expression ($1) }
  ;

selection_statement
  : IF LPAREN expression RPAREN statement %prec IFX
    { If ($3, $5, stmt ($endpos, $endpos) EmptyStatement) }
  | IF LPAREN expression RPAREN statement ELSE statement
    { If ($3, $5, $7) }
  | IF LPAREN is_pattern RPAREN statement %prec IFX
    { If ($3, $5, stmt ($endpos, $endpos) EmptyStatement) }
  | IF LPAREN is_pattern RPAREN statement ELSE statement
    { If ($3, $5, $7) }
  | IF LPAREN negated_is_pattern RPAREN statement %prec IFX
    { If ($3, $5, stmt ($endpos, $endpos) EmptyStatement) }
  | IF LPAREN negated_is_pattern RPAREN statement ELSE statement
    { CompileError.raise "if (!(e is T x)) cannot have an else clause." $loc($6) }
  | SWITCH LPAREN expression RPAREN LBRACE statement+ RBRACE
    { Switch ($3, $6) }
  ;

is_pattern
  : shift_expression IS qualified_name IDENTIFIER
    { is_pattern $sloc $1 $3 $loc($3) $4 $loc($4) }
  ;

negated_is_pattern
  : LOGNOT LPAREN is_pattern RPAREN
    { make_expr ~loc:$sloc (Unary (LogNot, $3)) }
  ;

iteration_statement
  : WHILE LPAREN expression RPAREN statement { While ($3, $5) }
  | DO statement WHILE LPAREN expression RPAREN SEMICOLON { DoWhile ($5, $2) }
  | FOR LPAREN expression_statement expression? SEMICOLON expression? RPAREN statement
    { For (stmt $loc($3) $3,
           $4,
           $6,
           $8)
    }
  | FOR LPAREN declaration(IDENTIFIER) expression? SEMICOLON expression? RPAREN statement
    { For (stmt $loc($3) (Declarations $3),
           $4,
           $6,
           $8)
    }
  | foreach_keyword LPAREN IDENTIFIER foreach_index? COLON expression RPAREN statement
    { ForEach { reverse = $1; elem = foreach_var $loc($3) $3; index = $4; container = $6; body = $8 } }
  ;

foreach_index
  : COMMA IDENTIFIER { foreach_var $loc($2) $2 }
  ;

jump_statement
  : GOTO IDENTIFIER SEMICOLON { Goto ($2) }
  | CONTINUE SEMICOLON { Continue }
  | BREAK SEMICOLON { Break }
  | RETURN expression? SEMICOLON { Return ($2) }
  | JUMP qualified_name SEMICOLON { Jump $2 }
  | JUMPS expression SEMICOLON { Jumps $2 }
  ;

rassign_statement
  : expression REFASSIGN expression SEMICOLON { RefAssign ($1, $3) }

objswap_statement
  : expression SWAP expression SEMICOLON { ObjSwap ($1, $3) }

assert_statement
  : ASSERT LPAREN expression RPAREN SEMICOLON
    { let args = [Some $3;
                  Some (make_expr ~loc:$loc($3) (ConstString (expr_to_string $3)));
                  Some (make_expr ~loc:$loc($1) (ConstString $startpos.Lexing.pos_fname));
                  Some (make_expr ~loc:$loc($1) (ConstInt $startpos.pos_lnum))] in
      Expression (make_expr ~loc:$sloc (Call (make_expr ~loc:$loc($1) (Ident ("assert", UnresolvedIdent)), args, UnresolvedCall))) }

declaration(X)
  : CONST declaration_specifiers separated_nonempty_list(COMMA, init_declarator(X)) SEMICOLON
    { { decl_loc = $sloc; typespec = $2; is_const_decls = true; vars = vardecls LocalVar true $2 $3 } }
  | declaration_specifiers separated_nonempty_list(COMMA, init_declarator(X)) SEMICOLON
    { { decl_loc = $sloc; typespec = $1; is_const_decls = false; vars = vardecls LocalVar false $1 $2 } }
  ;

declaration_specifiers
  : REF type_specifier { { location = $sloc; ty = Ref $2 } }
  | type_specifier { { location = $sloc; ty = $1 } }
  ;

init_declarator(X)
  : declarator(X) ASSIGN assign_expression { { $1 with initval = Some $3; loc = $sloc } }
  | declarator(X) { $1 }
  ;

declarator(X)
  : X { { name=$1; dims=[]; initval=None; loc=$sloc } }
  | array_allocation(X) { $1 }
  ;

array_allocation(X)
  : X LBRACKET expression RBRACKET { { name=$1; loc=$sloc; initval=None; dims=[$3] } }
  | array_allocation(X) LBRACKET expression RBRACKET
    { { $1 with dims = $3 :: $1.dims; loc = $sloc } }
  ;

external_declaration
  : global_declaration { Global $1 }
  | ioption(declaration_specifiers) qualified_funcname parameter_list(init_declarator(IDENTIFIER)) block
    { Function (named_func $sloc (Option.value $1 ~default:(implicit_void $symbolstartpos)) $2 $3 (Some $4)) }
  | HASH qualified_name LPAREN VOID? RPAREN block
    { Function { (func $sloc (implicit_void $symbolstartpos) $2 [] (Some $6)) with is_label=true } }
  | FUNCTYPE declaration_specifiers qualified_name functype_parameter_list SEMICOLON
    { FuncTypeDef (func $sloc $2 $3 $4 None) }
  | DELEGATE declaration_specifiers qualified_name functype_parameter_list SEMICOLON
    { DelegateDef (func $sloc $2 $3 $4 None) }
  | DELEGATE declaration_specifiers generic_name functype_parameter_list SEMICOLON
    { DelegateDef (func ~type_params:(type_params (snd $3)) $sloc $2 (fst $3) $4 None) }
  | struct_or_class struct_name loption(implements_clause) LBRACE struct_declaration* RBRACE SEMICOLON
    { let name, type_params = $2 in
      StructDef ({ loc = $sloc; is_class = $1; name; type_params; interfaces = $3; decls = $5 }) }
  | INTERFACE qualified_name LBRACE interface_declaration* RBRACE SEMICOLON
    { InterfaceDef ({ loc = $sloc; name = $2; decls = $4 }) }
  | ENUM enumerator_list SEMICOLON
    { Enum ({ loc=$sloc; name=None; values=$2 }) }
  | ENUM qualified_name enumerator_list SEMICOLON
    { Enum ({ loc=$sloc; name=Some $2; values=$3 }) }
  | GLOBALGROUP IDENTIFIER SEMICOLON
    { GlobalGroup { name = $2; loc = $loc; vardecls = [] } }
  | GLOBALGROUP IDENTIFIER LBRACE global_declaration* RBRACE
    { GlobalGroup { name = $2; loc = $loc; vardecls = $4 } }

global_declaration
  : declaration(qualified_name)
    { { $1 with vars = List.map (fun (d : variable) -> { d with kind = GlobalVar }) $1.vars } }
  | attributes declaration(qualified_name)
    { let save_name = save_name_of_attributes $1 in
      { $2 with vars = List.map (fun (d : variable) -> { d with kind = GlobalVar; save_name }) $2.vars } }

attributes
  : nonempty_list(attribute) { $1 }
  ;

attribute
  : LBRACKET IDENTIFIER LPAREN S_CONSTANT RPAREN RBRACKET { ($2, $4, $sloc) }
  ;

struct_name
  : qualified_name { ($1, []) }
  | generic_name { (fst $1, type_params (snd $1)) }
  ;

implements_clause
  : IMPLEMENTS separated_nonempty_list(COMMA, interface_name) { $2 }
  ;

interface_name
  : qualified_name { { ty = Unresolved $1; location = $sloc } }
  ;

hll_declaration
  : declaration_specifiers IDENTIFIER parameter_list(declarator(IDENTIFIER)) SEMICOLON
    { Function (func $sloc $1 $2 $3 None) }

%inline foreach_keyword
  : FOREACH { false }
  | FOREACH_R { true }
  ;

%inline struct_or_class
  : STRUCT { false }
  | CLASS { true }
  ;

enumerator_list
  : LBRACE enumerators RBRACE { List.rev $2 }
  ;

(* in reverse order *)
enumerators
  : enumerator { [$1] }
  | enumerators COMMA enumerator { $3 :: $1 }
  ;

enumerator
  : IDENTIFIER ASSIGN constant_expression { ($1, Some $3) }
  | IDENTIFIER { ($1, None) }
  ;

parameter_declaration(X)
  : declaration_specifiers X { vardecl Parameter false $1 { $2 with loc=$sloc } }
  ;

parameter_list(X)
  : LPAREN separated_list(COMMA, parameter_declaration(X)) RPAREN { $2 }
  | LPAREN VOID RPAREN { [] }
  ;

functype_parameter_declaration
  : declaration_specifiers { vardecl Parameter false $1 { name="<anonymous>"; dims=[]; initval=None; loc=$sloc } }
  | parameter_declaration(declarator(IDENTIFIER)) { $1 }
  ;

functype_parameter_list
  : LPAREN separated_list(COMMA, functype_parameter_declaration) RPAREN { $2 }
  ;

struct_declaration
  : access_specifier COLON
    { AccessSpecifier $1 }
  | CONST declaration_specifiers separated_nonempty_list(COMMA, init_declarator(IDENTIFIER)) SEMICOLON
    { let vars = vardecls ClassVar true $2 $3 in
      MemberDecl { decl_loc=$sloc; typespec=$2; is_const_decls = true; vars } }
  | member_declaration { $1 None }
  | attributes member_declaration { $2 (save_name_of_attributes $1) }
  | declaration_specifiers method_name parameter_list(init_declarator(IDENTIFIER)) opt_body
    { Method (named_func $sloc $1 $2 $3 $4) }
  | STATIC declaration_specifiers method_name parameter_list(init_declarator(IDENTIFIER)) opt_body
    { Method (named_func ~is_static:true $sloc $2 $3 $4 $5) }
  | IDENTIFIER parameter_list(init_declarator(IDENTIFIER)) opt_body
    { Constructor (func $sloc (implicit_void $symbolstartpos) $1 $2 $3) }
  | BITNOT IDENTIFIER LPAREN RPAREN opt_body
    { Destructor (func $sloc (implicit_void $symbolstartpos) ("~" ^ $2) [] $5) }
  ;

(* A declaration that can have attributes. The value is a function of the
   save_name attribute. *)
member_declaration
  : declaration_specifiers separated_nonempty_list(COMMA, init_declarator(IDENTIFIER)) SEMICOLON
    { fun save_name ->
      let vars = vardecls ?save_name ClassVar false $1 $2 in
      MemberDecl { decl_loc=$sloc; typespec=$1; is_const_decls = false; vars } }
  | declaration_specifiers IDENTIFIER LBRACE accessor+ RBRACE property_initializer?
    { fun save_name -> Property (property $sloc ?save_name ?initval:$6 ~is_event:false $1 $2 $4) }
  | EVENT declaration_specifiers IDENTIFIER SEMICOLON
    { fun save_name -> Property (property $sloc ?save_name ~is_event:true $2 $3 []) }
  | EVENT declaration_specifiers IDENTIFIER LBRACE accessor+ RBRACE
    { fun save_name -> Property (property $sloc ?save_name ~is_event:true $2 $3 $5) }
  ;

property_initializer
  : ASSIGN assign_expression SEMICOLON { $2 }
  ;

interface_declaration
  : declaration_specifiers method_name parameter_list(declarator(IDENTIFIER)) SEMICOLON
    { Method (named_func $sloc $1 $2 $3 None) }
  | declaration_specifiers IDENTIFIER LBRACE accessor+ RBRACE
    { Property (interface_property $sloc ~is_event:false $1 $2 $4) }
  | EVENT declaration_specifiers IDENTIFIER SEMICOLON
    { Property (interface_property $sloc ~is_event:true $2 $3 []) }
  ;

accessor
  : IDENTIFIER opt_body { (accessor_kind $1 $loc($1), $2, $sloc) }
  ;

access_specifier
  : PUBLIC { Public }
  | PRIVATE { Private }
  ;

opt_body
  : SEMICOLON { None }
  | block { Some $1 }
  ;
