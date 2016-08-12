open Format
open Std

module T = TuringMachine

exception E of string

let verbose = ref false

let read_tape () =
  let rec loop ls =
    let s = Scanf.scanf "%s " (fun x -> x) in
    if s <> "" then loop (s :: ls) else List.rev ls in
  loop []

let check_tape tape alphabet =
  let chk x = if not (List.mem x alphabet) then
    raise (E ("bad letter " ^ x)) in
  List.iter chk tape

let interpret fn =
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
  let pp_config q ls h rs = if !verbose then begin
    printf "@[%30s: %a <%s> %a@]@\n"
      q
      (pp_list_sep " " pp_string) (List.rev ls)
      h
      (pp_list_sep " " pp_string) rs
  end in
  let last_state = ref "<NOT_STARTED>" in
  let last_letter = ref "<NO_LETTER_SEEN>" in
  let rec loop q ls h rs =
    last_state := q;
    last_letter := h;
    pp_config q ls h rs;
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
    end in
  (* TODO: pattern match on exception instead of this ugly thing *)
  try loop T.start_state [] T.hash_letter tape
  with Not_found ->
    printf "@[STUCK (%s, %s)@]@\n" !last_state !last_letter

let () =
  let options = [ "-v", Arg.Set verbose, "verbose" ] in
  let usage = sprintf "usage: echo \"TAPE\" | %s [OPT] TMFILES" Sys.argv.(0) in
  if Array.length Sys.argv < 2 then printf "@[%s@]@\n" usage
  else Arg.parse options interpret usage
