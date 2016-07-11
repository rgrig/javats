open Format
open Std

type state = string
type letter = string
type movement =
  | Left
  | Right
  | Stay
(* what follows are extensions *)
  | Goto of letter

type transition =
  { old_state : state
  ; old_letter : letter
  ; new_state : state
  ; new_letters : letter list (* length 1 in non-extended TMs *)
  ; movement : movement }

type machine =
  { states : state list
  ; alphabet : letter list
  ; transitions : transition list }

let empty_machine =
  { states = []; alphabet = []; transitions = [] }

let start_state = "start"
let halt_state = "halt"
let hash_letter = "hash"

exception Typecheck of string

(* TODO: stay can only be used with exactly one new letter *)
let check ({ states; alphabet; transitions } as tm) =
  let list_mem xs =
    let h = Hashtbl.create (List.length xs) in
    let add x = Hashtbl.add h x () in
    List.iter add xs;
    Hashtbl.mem h in
  let is_state = list_mem states in
  let is_letter = list_mem alphabet in
  let check_state q =
    if not (is_state q) then raise (Typecheck ("undeclared state "^q)) in
  let check_letter l =
    if not (is_letter l) then raise (Typecheck ("undeclared letter "^l)) in
  let check_one_transition
    { old_state; old_letter; new_state; new_letters; movement }
  =
    check_state old_state;
    check_state new_state;
    check_letter old_letter;
    List.iter check_letter new_letters in
  List.iter check_one_transition transitions;
  tm

let any = "_"
let fix { states; alphabet; transitions } =
  let alphabet = uniq (hash_letter :: alphabet) in
  let states = uniq (halt_state :: states) in
  let defined = Hashtbl.create 101 in
  let register_definition { old_state; old_letter; _} =
    let k = (old_state, old_letter) in
    if Hashtbl.mem defined k then
      eprintf "@[WARNING: multiple rules for (%s,%s)@]@\n" old_state old_letter;
    Hashtbl.add defined k () in
  let is_defined = Hashtbl.mem defined in
  List.iter register_definition transitions;
  let expand
    ({ old_state; old_letter; new_state; new_letters; movement } as t)
  =
    if old_letter <> any then [t] else begin
      assert (new_letters = [any]);
      let rec f ts = function
        | [] -> ts
        | l :: ls ->
            if is_defined (old_state, l)
            then f ts ls
            else f ({ t with old_letter = l; new_letters = [l] } :: ts) ls in
      f [] alphabet
    end in
  let transitions = transitions >>= expand in
  let transitions =
    let halt_on a =
      { old_state = halt_state; old_letter = a
      ; new_state = halt_state; new_letters = [hash_letter]; movement = Stay }
    in
    list_map halt_on alphabet @ transitions in
  check { states; alphabet; transitions }

let pp_movement f = function
  | Left -> fprintf f "Left"
  | Right -> fprintf f "Right"
  | Stay -> fprintf f "Stay"
  | Goto _ -> fprintf f "TODO_GOTO"

let pp_one_transition f
  { old_state; old_letter; new_state; new_letters; movement }
=
  fprintf f "@[%s %s -> %s %a %a@]"
    old_state
    old_letter
    new_state
    (pp_list_sep ";" pp_string) new_letters
    pp_movement movement

let pp_nl pp f x =
  fprintf f "@\n%a" pp x

let pp_set pp m f xs =
  fprintf f "@[<2>%s {%a@]@\n}@\n" m (pp_list @@ pp_nl pp) xs

let pp_states = pp_set pp_string "States"
let pp_alphabet = pp_set pp_string "Alphabet"
let pp_transitions = pp_set pp_one_transition "Transitions"

let pp f tm =
  fprintf f "@[%a%a%a@]"
    pp_states tm.states
    pp_alphabet tm.alphabet
    pp_transitions tm.transitions
