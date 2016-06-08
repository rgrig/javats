open Format
open Std

module T = TuringMachine

let left = sprintf "left%s"
let right = sprintf "right%s"

let add_alphabet tm ram =
  let rec rvalue v acc = match v with
    | Ram.ConstArr (_, w) -> value w @@ acc
    | Ram.ConstSym x -> StringSet.add x @@ acc
    | _ -> acc
  and lvalue _ acc = acc
  and value v acc = match v with
    | Ram.L v -> lvalue v acc
    | Ram.R v -> rvalue v acc in
  let rec condition b acc = match b with
    | Ram.CondAtom (v1, _, v2) -> value v1 @@ value v2 @@ acc
    | Ram.CondOp (b1, _, b2) -> condition b1 @@ condition b2 @@ acc in
  let rec command x acc = match x with
    | Ram.CmdAssignment (l, v) -> lvalue l @@ value v @@ acc
    | Ram.CmdIf (b, cs)
    | Ram.CmdWhile (b, cs) -> condition b @@ List.fold_right command cs @@ acc
    | Ram.CmdMatch (v, bs) -> value v @@ List.fold_right branch bs @@ acc
    | Ram.CmdInc l | Ram.CmdDec l -> lvalue l @@ acc
    | _ -> acc
  and branch (v, cs) acc =
    value v @@ List.fold_right command cs @@ acc in
  let add f x = StringSet.add @@ f x in
  let letters = List.fold_right command ram.Ram.ram_body StringSet.empty in
  let letters = List.fold_right (add left) ram.Ram.ram_declarations letters in
  let letters = List.fold_right (add right) ram.Ram.ram_declarations letters in
  let letters =
    List.fold_right StringSet.add
      [ left "input"; right "input"
      ; "b0"; "b1"; "b0mark"; "b1mark"
      ; T.hash_letter ]
      letters in
  { tm with T.alphabet = StringSet.elements letters }

let add_transitions tm ts =
  { tm with T.transitions = ts @ tm.T.transitions }

let ( |> ) x f = f x
let seqs fs x = List.fold_left ( |> ) x fs

let handle_letter f tm =
  let new_state = fresh "state" in
  let tm = { tm with T.states = new_state :: tm.T.states } in
  (new_state, add_transitions tm (List.map (f new_state) tm.T.alphabet))

let goOne movement (old_state, tm) =
  let mk_t new_state old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [old_letter]; movement } in
  handle_letter mk_t tm

let goLeft = goOne T.Left
let goRight = goOne T.Right

let write l (old_state, tm) =
  let mk_t new_state old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [l]; movement = T.Stay } in
  handle_letter mk_t tm

let goTo movement l (old_state, tm) =
  let mk_t new_state old_letter =
    if l = old_letter
    then
      { T.old_state; old_letter
      ; new_state; new_letters = [old_letter]; movement = T.Stay }
    else
      { T.old_state; old_letter
      ; new_state = old_state; new_letters = [old_letter]; movement }
  in
  handle_letter mk_t tm

let goLeftTo = goTo T.Left
let goRightTo = goTo T.Right

let allocate_variables vs x =
  let init v =
    seqs [goRight; write (left v); goRight; write "b0"; goRight; write (right v)]
  in
  x
  |> goLeftTo T.hash_letter
  |> write (left "input")
  |> goRightTo T.hash_letter
  |> write (right "input")
  |> seqs (List.map init vs)

let desugar_ram { Ram.ram_declarations; ram_body } =
  let rec body = function
    | Ram.CmdWhile (b, cs) :: ds ->
        let l = fresh "whileLabel" in
        Ram.CmdLabel l
        :: Ram.CmdIf (b, body cs @ [Ram.CmdGoto l])
        :: body ds
    | Ram.CmdMatch (v, bs) :: ds ->
        let after = fresh "afterMatchLabel" in
        let f (w, cs) =
          let bl = fresh "matchBranchLabel" in
          ( Ram.CmdIf (Ram.CondAtom (v, Ram.PredEq, w), [ Ram.CmdGoto bl ])
          , Ram.CmdLabel bl :: body cs @ [ Ram.CmdGoto after ]) in
        let xs, ys = List.split (List.map f bs) in
        xs @ List.concat ys @ [ Ram.CmdLabel after ] @ body ds
    | [] -> []
    | c :: cs -> c :: body cs in
  { Ram.ram_declarations; ram_body = body ram_body }

let tm_of_ram ram =
  let ram = desugar_ram ram in
  let tm = { T.empty_machine with T.states = [ "start" ] } in
  let tm = add_alphabet tm ram in
  let q_afteralloc, tm =
    allocate_variables ram.Ram.ram_declarations ("start", tm) in
  (* todo: state for each label; convert; optimize *)
  tm
  (* todo () *)

let convert fn =
  let ram = Helper.parse_ram fn in
  Ram.check ram;
  let tm = tm_of_ram ram in
  let tmfn = change_suffix ".ram" ".tm" fn in
  let out = open_out tmfn in
  fprintf (formatter_of_out_channel out) "@[%a@]@?" T.pp tm;
  close_out_noerr out

let () =
  let usage = sprintf "usage: %s RAMFILES" Sys.argv.(0) in
  Arg.parse [] convert usage
