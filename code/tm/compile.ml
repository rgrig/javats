module A = Ackermann
module S = Syntax

let (>>=) f xs = List.concat (List.map f xs)
let rec rep f = function
  | 0 -> []
  | k -> f () :: rep f (k - 1)


let fresh_label =
  let n = ref (-1) in
  fun () -> incr n; !n

let rec phase1_n env cs =
  let n = List.length cs in
  let ls = rep fresh_label (n + 1) in
  let rec go acc ls cs = match ls, cs with
    | lp :: ln :: ls, c :: cs -> go (phase1_1 env lp ln c @ acc) (ln :: ls) cs
    | _, [] -> acc
    | _ -> failwith "internal (a87da)" in
  go [] ls cs

and phase1_1 env before after = function
  | S.Call (ys, n, xs) ->
      
      failwith "todo"
  | S.Ct (x, c) ->
      failwith "todo"
  | S.Dec x ->
      failwith "todo"
  | S.Halt ->
      [ I1. HALT ]
  | S.Ifeq (x, y, cs) ->
      failwith "todo"
  | S.Ifgt (x, y, cs) ->
      failwith "todo"
  | S.Inc x ->
      failwith "todo"
  | S.Ret ->
      failwith "todo"

let phase1 procs =
  failwith "todo"
