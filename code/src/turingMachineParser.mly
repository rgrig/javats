%{
  module T = TuringMachine
%}

%token ALPHABET
%token CLOSE
%token EOF
%token HALT
%token LEFT
%token OPEN
%token RIGHT
%token STATES
%token STAY
%token TO
%token TRANSITIONS

%token <string> ID

%start <TuringMachine.machine> machine

%%

machine:
  s=states_declaration
  a=alphabet_declaration
  t=transition_function
  EOF
   {{ T.states = s; alphabet = T.hash_letter :: a; transitions = t }}
;

states_declaration:
  STATES s=delimited(OPEN, list(ID), CLOSE)
    { s }
;

alphabet_declaration:
  ALPHABET a=delimited(OPEN, list(ID), CLOSE)
    { a }
;

transition_function:
  TRANSITIONS t=delimited(OPEN, list(transition), CLOSE)
    { t }
;

transition:
    old_state=ID old_letter=ID TO new_state=ID new_letter=ID d=direction
      { (old_state, old_letter, new_state, new_letter, d) }
  | old_state=ID old_letter=ID TO HALT
      { (old_state, old_letter, "halt", T.hash_letter, T.Stay) }
;

direction:
    LEFT  { T.Left }
  | RIGHT { T.Right }
  | STAY  { T.Stay }
;


%%


