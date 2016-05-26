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

%start <Ram.machine> machine

%%

machine:
    xs=variables_declaration
    cs=body
    EOF
      {{ R.ram_declarations = xs; ram_body = cs }}
;

variables_declaration:
    VAR xs=separated_nonempty_list(COMMA, ID)
      { xs }
;

body: cs=command* { cs };

command:
    l=label COLON { R.CmdLabel l }
  | l=variable GET r=value { R.CmdAssignment (l, r) }
  | IF c=condition LC b=body RC { R.CmdIf (c, b) }
  | WHILE c=condition LC b=body RC { R.CmdWhile (c, b) }
  | MATCH v=value LC bs=match_branch* RC { R.CmdMatch (v, bs) }
  | INC x=variable { R.CmdInc x }
  | DEC x=variable { R.CmdDec x }
  | GOTO l=label { R.CmdGoto l }
  | HALT { R.CmdHalt }
;

label:  l=ID { l };

variable:
    v=simple_variable
      { R.LSimple v }
  | a=ID LB xs=separated_list(COMMA, simple_value) RB
      { R.LArray (a, xs) }
;

simple_variable:
    x=ID { x }
;

value:
    v=simple_value
      { R.RSimple v }
  | LEN LP x=variable RP
      { R.RLen x }
  | ARRAY LB ss=separated_nonempty_list(COMMA,simple_value) RB LP d=simple_value RP
      { R.RConstArray (ss, d) }
;

simple_value:
    v=simple_variable { R.RVar v }
  | c=NUM { R.RConstNum c }
;

match_branch: v=pair(value, delimited(LC, body, RC)) {v};

condition:
  x=one_condition xs=condition_cont*
    { mk_cond x xs }
;

one_condition:
    l=simple_value o=compare_op r=simple_value
      { (l, o, r) }
;

condition_cont: v=pair(logic_op, one_condition) {v};

logic_op:
    AND { R.OpAnd }
  | OR { R.OpOr }
;

compare_op:
    EQ { R.PredEq }
  | NEQ { R.PredNeq }
;


%%

