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
let fix { states; alphabet; transitions } =
  let alphabet = uniq (hash_letter :: alphabet) in
  let states = uniq (halt_state :: states) in
  let transitions =
    List.map (fun a -> (halt_state, a, halt_state, hash_letter, Stay)) alphabet
    @ transitions in
  { states; alphabet; transitions }

