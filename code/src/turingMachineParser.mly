%{
  module T = TuringMachine
%}

%token ALPHABET
%token CLOSE
%token HALT
%token LEFT
%token OPEN
%token RIGHT
%token STATES
%token STAY
%token TO
%token TRANSITIONS

%token <string> ID

%start <unit> machine

%%

machine:
  states_declaration
  alphabet_declaration
  transition_function
  {()}
;

states_declaration:
  STATES delimited(OPEN, list(ID), CLOSE)
  {()}
;

alphabet_declaration:
  ALPHABET delimited(OPEN, list(ID), CLOSE)
  {()}
;

transition_function:
  TRANSITIONS delimited(OPEN, list(transition), CLOSE)
  {()}
;

transition:
    ID ID TO ID ID direction {()}
  | ID ID TO HALT {()}
;

direction:
    LEFT {()}
  | RIGHT {()}
  | STAY {()}
;


%%


