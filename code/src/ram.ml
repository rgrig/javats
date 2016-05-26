type label = string
type simple_variable = string

type simple_value =
  | RVar of simple_variable
  | RConstNum of int

type variable =
  | LSimple of simple_variable
  | LArray of simple_variable * simple_value list

type value =
  | RSimple of simple_value
  | RLen of variable
  | RConstArray of simple_value list * simple_value (* sizes, then init value *)

type binpred = PredEq | PredNeq
type bool_binop = OpOr | OpAnd

type condition =
  | CondAtom of simple_value * binpred * simple_value
  | CondOp of condition * bool_binop * condition

type command =
  | CmdLabel of label
  | CmdGoto of label
  | CmdAssignment of variable * value
  | CmdIf of condition * command list
  | CmdWhile of condition * command list
  | CmdMatch of value * (value * command list) list
  | CmdInc of variable
  | CmdDec of variable
  | CmdHalt

type machine =
  { ram_declarations : string list
  ; ram_body : command list }

