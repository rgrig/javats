open Printf

module A = Ackermann
module S = Syntax

(* since values are [int], overflows are a pb *)
type environment = (S.var * int) list

let lookup_proc all n =
  let is_n = function S.Proc (_, n', _, _, _) -> n = n' in
  let S.Proc (ys, _, xs, zs, cs) = List.find is_n all in
  (ys, xs, zs, cs)

let lookup env x =
  try
    List.assoc x env
  with Not_found ->
    failwith ("failed lookup of " ^ x)

let update env x v =
  (x, v) :: List.remove_assoc x env

(* hacks *)
exception Halt
exception Ret of environment

let rec eval_n all env cs =
  List.fold_left (eval_1 all) env cs

and eval_1 all env = function
  | S.Call (ys, n, xs) ->
      printf "call %s\n" n;
      let ys', xs', zs, cs = lookup_proc all n in
      let zero x = (x, 0) in
      let get_arg (x, x') = (x', lookup env x) in
      let args = List.combine xs xs' in
      let env' = List.map get_arg args @ List.map zero zs in
      let env' = try eval_n all env' cs with Ret e -> e in
      let rets = List.combine ys ys' in
      let read_ret e (y, y') = update e y (lookup env' y') in
      List.fold_left read_ret env rets
  | S.Ct (x, c) ->
      printf "ct %s := %d\n" x c;
      update env x c
  | S.Dec x ->
      printf "dec %s\n" x;
      let vx = lookup env x in
      if vx < 0 then begin
        printf "negative %s?\n" x;
        raise Halt; (* tricky *)
      end;
      update env x (vx - 1)
  | S.Halt -> raise Halt
  | S.Ifeq (x, y, cs) ->
      printf "ifeq %s %s\n" x y;
      let vx, vy = lookup env x, lookup env y in
      if vx = vy then eval_n all env cs else env
  | S.Ifgt (x, y, cs) ->
      printf "ifgt %s %s\n" x y;
      let vx, vy = lookup env x, lookup env y in
      if vx > vy then eval_n all env cs else env
  | S.Inc x ->
      printf "inc %s\n" x;
      update env x (lookup env x + 1)
  | S.Ret ->
      printf "ret\n";
      raise (Ret env)

let _ =
  eval_1 A.program [] (S.call [] "main" [])
