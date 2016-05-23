{
  open CfgParser
}

let terminal    = ['a'-'z'] ['a'-'z' 'A'-'Z']*
let nonterminal = ['A'-'Z'] ['a'-'z' 'A'-'Z']*
let ws = [' ' '\t' '\r']+

rule token = parse
  | ws { token lexbuf }
  | "//" [^ '\n']* { token lexbuf }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | ':' { IS }
  | '|' { ALT }
  | ";" { RULEEND }
  | terminal as x { TERMINAL x }
  | nonterminal as x { NONTERMINAL x }
  | eof { EOF }
  | _ { raise Error }

{
}
