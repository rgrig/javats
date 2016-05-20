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
