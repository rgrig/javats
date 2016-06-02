{
  open TuringMachineParser

  let keyword =
    let table = Hashtbl.create 53 in
    List.iter (fun (k, v) -> Hashtbl.add table k v)
      [ "Alphabet", ALPHABET
      ; "Halt", HALT
      ; "Left", LEFT
      ; "Right", RIGHT
      ; "States", STATES
      ; "Stay", STAY
      ; "Transitions", TRANSITIONS ];
    fun id -> (try Hashtbl.find table id with Not_found -> ID id)
}

let id = ['a'-'z' 'A'-'Z'] ['a'-'z' 'A'-'Z' '0'-'9']*
let ws = [' ' '\t' '\r']+

rule token = parse
  | ws { token lexbuf }
  | "//" [^ '\n']* { token lexbuf }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | '{' { OPEN }
  | '}' { CLOSE }
  | "->" { TO }
  | '_' { ANY }
  | ';' { SEMI }
  | id as x { keyword x }
  | eof { EOF }
  | _ { raise Error }

{
}
