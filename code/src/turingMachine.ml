open Std

type state = string
type letter = string
type direction =
  | Left
  | Right
  | Stay

type transition =
  state * letter * state * letter * direction

type machine =
  { states : state list
  ; alphabet : letter list
  ; transitions : transition list }

let uniq xs =
  let rec f xs y = function
    | [] -> y :: xs
    | z :: zs -> if z = y then f xs y zs else f (y :: xs) z zs in
  match List.sort compare xs with
  | [] -> []
  | x :: xs -> f [] x xs

let halt_state = "halt"
let hash_letter = "hash"

exception Typecheck of string

let check ({ states; alphabet; transitions } as tm) =
  let check_state q =
    if not (List.mem q states) then raise (Typecheck ("undeclared state "^q)) in
  let check_letter l =
    if not (List.mem l alphabet) then raise (Typecheck ("undeclared letter "^l)) in
  let check_one_transition (oq, ol, nq, nl, d) =
    check_state oq;
    check_state nq;
    check_letter ol;
    check_letter nl in
  List.iter check_one_transition transitions;
  tm

let any = "_"
let fix { states; alphabet; transitions } =
  let alphabet = uniq (hash_letter :: alphabet) in
  let states = uniq (halt_state :: states) in
  let defined = Hashtbl.create 101 in
  let register_definition (q, l, _, _, _) = Hashtbl.add defined (q, l) None in
  let is_defined = Hashtbl.mem defined in
  List.iter register_definition transitions;
  let expand ((oq, ol, nq, nl, d) as t) =
    if ol <> any then [t] else begin
      assert (nl = any);
      let rec f ts = function
        | [] -> ts
        | l :: ls ->
            if is_defined (oq, l) || l = hash_letter
            then f ts ls
            else f ((oq, l, nq, l, d) :: ts) ls in
      f [] alphabet
    end in
  let transitions = transitions >>= expand in
  let transitions =
    List.map (fun a -> (halt_state, a, halt_state, hash_letter, Stay)) alphabet
    @ transitions in
  check { states; alphabet; transitions }

