type arg = string
type local = string
type name = string
type ret = string
type var = string

type command =
  | Call of ret list * name * arg list
  | Ct of var * int
  | Dec of var
  | Halt
  | Ifeq of var * var * command list
  | Ifgt of var * var * command list
  | Inc of var
  | Ret

type procedure =
  | Proc of ret list * name * arg list * local list * command list

let call xs n ys = Call (xs, n, ys)
let ct x y = Ct (x, y)
let dec x = Dec x
let halt = Halt
let ifeq x y cs = Ifeq (x, y, cs)
let ifgt x y cs = Ifgt (x, y, cs)
let inc x = Inc x
let proc xs n ys zs cs = Proc (xs, n, ys, zs, cs)
let ret = Ret

