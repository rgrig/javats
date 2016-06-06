open Format
open Std

module T = TuringMachine

let add_alphabet tm cs =
  let condition b acc = todo () in
  let lvalue v acc = todo () in
  let value v acc = todo () in
  let rec command x acc = match x with
    | Ram.CmdAssignment (l, v) -> lvalue l @@ value v @@ acc
    | Ram.CmdIf (b, cs)
    | Ram.CmdWhile (b, cs) -> condition b @@ List.fold_right command cs @@ acc
    | Ram.CmdMatch (v, bs) -> value v @@ List.fold_right branch bs @@ acc
    | Ram.CmdInc l | Ram.CmdDec l -> lvalue l @@ acc
    | _ -> acc
  and branch (v, cs) acc =
    value v @@ List.fold_right command cs @@ acc in
  todo ()

let add_transitions tm ts =
  let a = List.length tm.T.transitions in
  let r = { tm with T.transitions = ts @ tm.T.transitions } in
  let b = List.length ts in
  let c = List.length r.T.transitions in
  printf "@[%d+%d=%d@]@\n" a b c;
  r

let mk_state () =
  fresh "state"

let left = sprintf "left%s"
let right = sprintf "right%s"

let ( |> ) x f = f x
let seqs fs x = List.fold_left ( |> ) x fs

let handle_letter f tm =
  let new_state = mk_state () in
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

let tm_of_ram { Ram.ram_declarations; ram_body } =
  let tm = T.empty_machine in
  let tm = add_alphabet tm ram_body in
  printf "@[decls %a@]@\n" (pp_list_sep "," pp_string) ram_declarations;
  let q_afteralloc, tm = allocate_variables ram_declarations ("start", tm) in
  tm
  (* todo () *)

let convert fn =
  let ram = Helper.parse_ram fn in
  Ram.check ram;
  printf "@[%a@]@\n" T.pp (tm_of_ram ram)

let () =
  let usage = sprintf "usage: %s RAMFILES" Sys.argv.(0) in
  Arg.parse [] convert usage
