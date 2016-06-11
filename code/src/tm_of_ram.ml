open Format
open Std

module T = TuringMachine

let left = sprintf "left%s"
let right = sprintf "right%s"
let targetMark = "targetMark"
let arrayMarker i = sprintf "arrayMarker%d" i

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
      ; "b0"; "b1"
      ; targetMark
      (* XXX add arrayMarker *)
      ; T.hash_letter ]
      letters in
  { tm with T.alphabet = StringSet.elements letters }

let add_transitions tm ts =
  { tm with T.transitions = ts @ tm.T.transitions }

let ( |> ) x f = f x
let ( & ) f g x = x |> f |> g
let seqs fs x = List.fold_left ( |> ) x fs
let nop x = x

type transformer = (T.state * T.machine) -> (T.state * T.machine)
type branch = (T.state * T.machine) -> (T.state * T.state * T.machine)
type join = (T.state * T.state * T.machine) -> (T.state * T.machine)

let handle_alphabet new_state f tm =
  let tm = { tm with T.states = new_state :: tm.T.states } in
  add_transitions tm (List.map (f new_state) tm.T.alphabet)

let handle_alphabet_fresh f tm : (T.state * T.machine) =
  let new_state = fresh "state" in
  (new_state, handle_alphabet new_state f tm)

let goOne movement : transformer =
  fun (old_state, tm) ->
  let mk_t new_state old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [old_letter]; movement } in
  handle_alphabet_fresh mk_t tm

let goLeft : transformer = goOne T.Left
let goRight : transformer = goOne T.Right

let write l : transformer =
  fun (old_state, tm) ->
  let mk_t new_state old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [l]; movement = T.Stay } in
  handle_alphabet_fresh mk_t tm

let goTo movement l : transformer =
  fun (old_state, tm) ->
  let mk_t new_state old_letter =
    if l = old_letter
    then
      { T.old_state; old_letter
      ; new_state; new_letters = [old_letter]; movement = T.Stay }
    else
      { T.old_state; old_letter
      ; new_state = old_state; new_letters = [old_letter]; movement }
  in
  handle_alphabet_fresh mk_t tm

let goLeftTo : T.letter -> transformer = goTo T.Left
let goRightTo : T.letter -> transformer = goTo T.Right

let insertOnRight (mark : T.letter) : transformer =
  let do_insert (old_state, tm) =
    let mk_t new_state old_letter =
      { T.old_state; old_letter
      ; new_state; new_letters = [old_letter; mark]; movement = T.Left } in
    handle_alphabet_fresh mk_t tm in
  ( do_insert & goRight )


let allocate_variables vs : transformer =
  let init v =
    ( goRight
    & write (left v)
    & goRight
    & write "b0"
    & goRight
    & write (right v) )
  in
  ( goLeftTo T.hash_letter
  & write (left "input")
  & goRightTo T.hash_letter
  & write (right "input")
  & seqs (List.map init vs) )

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

let get_state_of_label { Ram.ram_declarations; ram_body } =
  let rec command x acc = match x with
    | Ram.CmdLabel l ->
        assert (not (StringMap.mem l acc)); (* typechecker should catch this *)
        StringMap.add l l acc
    | Ram.CmdIf (_, cs) -> List.fold_right command cs acc
    | Ram.CmdWhile _ | Ram.CmdMatch _ -> failwith "INTERNAL (yqbfcublou)"
    | _ -> acc in
  let state_of_label = List.fold_right command ram_body StringMap.empty in
  (fun l -> StringMap.find l state_of_label)

let changeToState new_state : transformer =
  fun (old_state, tm) ->
  let mk_t new_state old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [old_letter]; movement = T.Stay } in
  (new_state, handle_alphabet new_state mk_t tm)

let deleteAndGoRight mark : transformer =
  todo ()

let ifNotZero ys ns : branch =
  todo ()

let pickYes label : join = fun (y, n, tm) ->
  let _, tm = changeToState label (n, tm) in
  (y, tm)

let pickNo label : join = fun (y, n, tm) ->
  let _, tm = changeToState label (y, tm) in
  (n, tm)

let join : join = fun (y, n, tm) ->
  let _, tm = changeToState n (y, tm) in
  (n, tm)

let decrement : transformer =
  (fun _ -> todo ())

let var_of_value = function
  | Ram.L (Ram.Var v) -> v
  | _ -> failwith "INTERNAL: see array_auxiliaries"

let markArr mark a vs : transformer =
  let index i v =
    let label = fresh "state" in
    ( deleteAndGoRight mark
    & insertOnRight mark
    & changeToState label
    & goLeftTo (left "input")
    & goRightTo (left v)
    & ifNotZero
      ( decrement
      & goLeftTo (left "input")
      & goRightTo mark
      & deleteAndGoRight mark
      & goRightTo (arrayMarker i)
      & insertOnRight mark )
      ( nop )
    & pickYes label )
  in
  ( goLeftTo (left "input")
  & goRightTo (left a)
  & insertOnRight mark
  & goRight (* on mark *)
  & seqs (list_mapi index vs) )

let markVar mark v : transformer =
  markArr mark v []

let markLvalue mark lvalue : transformer = match lvalue with
  | Ram.Var v -> markVar mark v
  | Ram.Arr (a, vs) -> markArr mark a (List.map var_of_value vs)

let eraseBitsAfter mark : transformer = fun x ->
  todo ()

let assign value : transformer =
  todo ()

let convert_assignment left right : transformer =
  ( markLvalue targetMark left
  & eraseBitsAfter targetMark
  & assign right )

let rec convert_command state_of_label cmd : transformer =
  match cmd with
  | Ram.CmdLabel l -> nop
  | Ram.CmdGoto l -> changeToState (state_of_label l)
  | Ram.CmdAssignment (l, v) -> convert_assignment l v
  | Ram.CmdIf (b, cs) -> todo ()
  | Ram.CmdWhile _ | Ram.CmdMatch _ -> failwith "INTERNAL (pvmlthybjs)"
  | Ram.CmdInc l -> todo ()
  | Ram.CmdDec l -> todo ()
  | Ram.CmdHalt -> changeToState T.halt_state

(* Make sure all array accesses are of one of the following form:
  a)  a[i,j,k]:=v; i:=0; j:=0; k:=0
  b)  v:=a[i,j,k]; i:=0; j:=0; k:=0
The i,j,k,v are variable. The reset of i,j,k will be implicit, meaning that the
data structure will only have the first assignment, but the later translation to
TM will implicitly reset the indices. This transformation may introduce
auxiliary variables. *)
let array_auxiliaries ram =
  ram (* TODO *)

let tm_of_ram ram =
  let ram = desugar_ram ram in
  let ram = array_auxiliaries ram in
  let tm = { T.empty_machine with T.states = [ "start" ] } in
  let tm = add_alphabet tm ram in
  let convert_command = convert_command (get_state_of_label ram) in
  let q_stuck, tm = ("start", tm)
    |> allocate_variables ram.Ram.ram_declarations
    |> seqs (List.map convert_command ram.Ram.ram_body)
  in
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
