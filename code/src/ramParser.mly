%{
  module R = Ram

  let mk_cond x xs =
    let mk_atom (l, o, r) = R.CondAtom (l, o, r) in
    let mk_op (l, o, r) = R.CondOp (l, o, r) in
    let rec go x = function
      | [] -> x
      | (o, y) :: ys -> mk_op (x, o, go (mk_atom y) ys) in
    go (mk_atom x) xs
%}

%token AND
%token ARRAY
%token COLON
%token COMMA
%token DEC
%token ELSE
%token EOF
%token EQ
%token GET
%token GOTO
%token HALT
%token IF
%token INC
%token LB
%token LC
%token LP
%token LEN
%token MATCH
%token NEQ
%token OR
%token RB
%token RC
%token RP
%token VAR
%token WHILE

%token <string> ID
%token <int> NUM
%token <string> SYM

%start <Ram.machine> machine

%%

machine:
    xs=loption(variables_declaration)
    cs=body
    EOF
      { { R.ram_declarations = Ram.input :: Ram.n :: xs
        ; ram_body = cs } }
;

variables_declaration:
    VAR xs=separated_nonempty_list(COMMA, ID)
      { xs }
;

body: cs=command* { cs };

command:
    l=label COLON { R.CmdLabel l }
  | GOTO l=label { R.CmdGoto l }
  | l=lvalue GET r=value { R.CmdAssignment (l, r) }
  | IF c=condition
    by=delimited(LC, body, RC)
    bn=loption(preceded(ELSE, delimited(LC, body, RC)))
    { R.CmdIf (c, by, bn) }
  | WHILE c=condition LC b=body RC { R.CmdWhile (c, b) }
  | MATCH v=value LC bs=match_branch* RC { R.CmdMatch (v, bs) }
  | INC x=lvalue { R.CmdInc x }
  | DEC x=lvalue { R.CmdDec x }
  | HALT { R.CmdHalt }
;

label:  l=ID { l };

lvalue:
    v=ID { R.Var v }
  | a=ID LB xs=separated_nonempty_list(COMMA, value) RB { R.Arr (a, xs) }
;

rvalue:
    LEN LP l=lvalue RP { R.Len l }
  | ARRAY LB xs=separated_nonempty_list(COMMA, value) RB LP d=value RP
      { R.ConstArr (xs, d) }
  | x=NUM { R.ConstNum x }
  | x=SYM { R.ConstSym x }
;

value:
    l=lvalue { R.L l }
  | r=rvalue { R.R r }
;

match_branch: v=pair(value, delimited(LC, body, RC)) { v };

condition:
  (* TODO: Parse properly; e.g., allow parentheses. *)
  x=one_condition xs=condition_cont*
    { mk_cond x xs }
;

one_condition:
    l=value o=compare_op r=value
      { (l, o, r) }
;

condition_cont: v=pair(logic_op, one_condition) { v };

logic_op:
    AND { R.OpAnd }
  | OR { R.OpOr }
;

compare_op:
    EQ { R.PredEq }
  | NEQ { R.PredNeq }
;


%%

