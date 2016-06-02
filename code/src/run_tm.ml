open Format
open Std

module T = TuringMachine

exception E of string

let read_tape () =
  let rec loop ls =
    let s = Scanf.scanf "%s " (fun x -> x) in
    if s <> "" then loop (s :: ls) else List.rev ls in
  loop []

let check_tape tape alphabet =
  let chk x = if not (List.mem x alphabet) then
    raise (E ("bad letter " ^ x)) in
  List.iter chk tape

let interpret fn init =
  let tm = Helper.parse_tm fn in
  let tape = read_tape () in
  check_tape tape tm.T.alphabet;
  let delta = Hashtbl.create 101 in
  let register_transition
    { T.old_state; old_letter; new_state; new_letters; movement }
  =
    let g = (old_state, old_letter) in
    let a = (new_state, new_letters, movement) in
    Hashtbl.add delta g a in
  List.iter register_transition tm.T.transitions;
  let pp_config q ls h rs =
    printf "@[%10s: %a <%s> %a@]@\n"
      q
      (pp_list_sep " " pp_string) (List.rev ls)
      h
      (pp_list_sep " " pp_string) rs in
  let rec loop q ls h rs =
    pp_config q ls h rs;
    try
      let nq, nhs, m = Hashtbl.find delta (q, h) in
      if nq = T.halt_state then
        printf "@[HALT@]@\n"
      else begin
        match m with
        | T.Left ->
            let rs = nhs @ rs in
            (match ls with
            | [] -> loop nq [] T.hash_letter rs
            | l :: ls -> loop nq ls l rs)
        | T.Right ->
            let ls = List.rev_append nhs ls in
            (match rs with
            | [] -> loop nq ls T.hash_letter []
            | r :: rs -> loop nq ls r rs)
        | T.Stay ->
            (match nhs with [h] -> loop nq ls h rs | _ -> assert false)
        | T.Goto mark -> todo ()
      end
    with Not_found ->
      printf "@[STUCK (%s, %s)@]@\n" q h
  in
  (match tape with
  | [] -> loop init [] T.hash_letter []
  | r :: rs -> loop init [] r rs)

let () =
  if Array.length Sys.argv <> 3 then
    printf "@[usage: echo \"TAPE\" | %s TM INIT@." Sys.argv.(0)
  else
    interpret Sys.argv.(1) Sys.argv.(2)

