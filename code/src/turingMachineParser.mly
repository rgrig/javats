%{
  module T = TuringMachine
%}

%token ALPHABET
%token ANY
%token CLOSE
%token EOF
%token HALT
%token LEFT
%token OPEN
%token RIGHT
%token SEMI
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
    { T.fix { T.states = s; alphabet = a; transitions = t }}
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
    old_state=ID old_letter=ID
    TO
    new_state=ID
    nl=ID nls=list(preceded(SEMI,ID))
    movement=direction
      { { T.old_state
        ; old_letter
        ; new_state
        ; new_letters = nl :: nls
        ; movement } }
  | old_state=ID old_letter=ID TO HALT
      { { T.old_state
        ; old_letter
        ; new_state = T.halt_state
        ; new_letters = [T.hash_letter]
        ; movement = T.Stay } }
  | old_state=ID ANY TO movement=direction
      { { T.old_state
        ; old_letter = T.any
        ; new_state = old_state
        ; new_letters = [T.any]
        ; movement } }
  | old_state=ID ANY TO new_state=ID
      { { T.old_state
        ; old_letter = T.any
        ; new_state
        ; new_letters = [T.any]
        ; movement = T.Stay } }
;

direction:
    LEFT  { T.Left }
  | RIGHT { T.Right }
  | STAY  { T.Stay }
;

%%


