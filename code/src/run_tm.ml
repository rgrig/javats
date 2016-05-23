open Format

module T = TuringMachine

exception E of string

let read_tape () =
  let tape = Hashtbl.create 101 in
  let position = ref 0 in
  let rec loop () =
    incr position;
    let s = Scanf.scanf "%s " (fun x->x) in
    if s <> "" then begin
      Hashtbl.add tape !position s;
      loop ()
    end in
  loop ();
  tape

let check_tape tape alphabet =
  let chk _ x = if not (List.mem x alphabet) then
    raise (E ("bad letter " ^ x)) in
  Hashtbl.iter chk tape

let interpret fn init =
  let tm = Helper.parse_tm fn in
  let tape = read_tape () in
  check_tape tape tm.T.alphabet;
  let delta = Hashtbl.create 101 in
  let register_transition (oq, ol, nq, nl, d) =
    Hashtbl.add delta (oq, ol) (nq, nl, d) in
  List.iter register_transition tm.T.transitions;
  let position = ref 1 in
  let state = ref init in
  let pm, pM = ref 1, ref (Hashtbl.length tape) in
  let rec loop n = if n > 0 then begin
    printf "@[%s:" !state;
    for i = !pm to !pM do begin
      printf " %s" (Hashtbl.find tape i);
      if i = !position then printf "#"
    end done;
    printf "@.";
    if !state <> T.halt_state then begin
      let nq, nl, d =
        let ol =
          try Hashtbl.find tape !position
          with Not_found ->
            (pm := min !pm !position; pM := max !pM !position; T.hash_letter) in
        try Hashtbl.find delta (!state, ol)
        with Not_found ->
          printf "STUCK (%s, %s)@\n" !state ol;
          raise Not_found in
      state := nq;
      Hashtbl.replace tape !position nl;
      (match d with T.Left -> decr position | T.Right -> incr position | _->());
      loop (n - 1)
    end
  end in
  loop 1000

let () =
  if Array.length Sys.argv <> 3 then
    printf "@[usage: echo \"TAPE\" | %s TM INIT@." Sys.argv.(0)
  else
    interpret Sys.argv.(1) Sys.argv.(2)

