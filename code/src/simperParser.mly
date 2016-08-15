%{
  module S = Simper

  let mk_cond x xs =
    let mk_atom (l, o, r) = S.CondAtom (l, o, r) in
    let mk_op (l, o, r) = S.CondOp (l, o, r) in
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
%token NEQ
%token OR
%token RB
%token RC
%token RP
%token SWITCH
%token VAR
%token WHILE

%token <string> ID
%token <int> NUM
%token <string> SYM

%start <Simper.machine> machine

%%

machine:
    xs=loption(variables_declaration)
    cs=body
    EOF
      { { S.ram_declarations = S.input :: S.n :: xs
        ; ram_body = cs } }
;

variables_declaration:
    VAR xs=separated_nonempty_list(COMMA, ID)
      { xs }
;

body: cs=command* { cs };

command:
    l=label COLON { S.CmdLabel l }
  | GOTO l=label { S.CmdGoto l }
  | l=lvalue GET r=value { S.CmdAssignment (l, r) }
  | IF c=condition
    by=delimited(LC, body, RC)
    bn=loption(preceded(ELSE, delimited(LC, body, RC)))
    { S.CmdIf (c, by, bn) }
  | WHILE c=condition LC b=body RC { S.CmdWhile (c, b) }
  | SWITCH v=value LC bs=switch_branch* RC { S.CmdSwitch (v, bs) }
  | INC x=lvalue { S.CmdInc x }
  | DEC x=lvalue { S.CmdDec x }
  | HALT { S.CmdHalt }
;

label:  l=ID { l };

lvalue:
    v=ID { S.Var v }
  | a=ID LB xs=separated_nonempty_list(COMMA, value) RB { S.Arr (a, xs) }
;

rvalue:
    ARRAY LB xs=separated_nonempty_list(COMMA, value) RB LP d=value RP
      { S.ConstArr (xs, d) }
  | x=NUM { S.ConstNum x }
  | x=SYM { S.ConstSym x }
;

value:
    l=lvalue { S.L l }
  | r=rvalue { S.R r }
;

switch_branch: v=pair(value, delimited(LC, body, RC)) { v };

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
    AND { S.OpAnd }
  | OR { S.OpOr }
;

compare_op:
    EQ { S.PredEq }
  | NEQ { S.PredNeq }
;


%%

