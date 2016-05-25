%{
  module R = Ram
%}

%token AND
%token ARRAY
%token COMMA
%token DEC
%token EOF
%token EQ
%token GET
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
    variables_declaration
    body
    EOF
      { () }
;

variables_declaration:
    VAR separated_nonempty_list(COMMA, ID)
      { () }
;

body:
    command*
      { () }
;

command:
    variable GET value {()}
  | IF condition LC body RC {()}
  | WHILE condition LC body RC {()}
  | MATCH value LC match_branch* RC {()}
  | INC variable {()}
  | DEC variable {()}
  | HALT {()}
;

variable:
    ID {()}
  | ID LB separated_list(COMMA, value) RB {()}
;

constant:
    NUM {()}
;

value:
    variable {()}
  | constant {()}
  | LEN LP variable RP {()}
  | ARRAY LB separated_nonempty_list(COMMA,value) RB LP value RP {()}
  (* XXX: separate out "simple" values? *)
;

match_branch:
    value LC body RC {()}
;

condition:
  one_condition condition_cont* {()}
;

one_condition:
    value compare_op value {()}
;

condition_cont:
    logic_op one_condition {()}
;

logic_op:
    AND {()}
  | OR {()}
;

compare_op:
    EQ {()}
  | NEQ {()}
;


%%

