{
  open SimperParser

  let keyword =
    let table = Hashtbl.create 53 in
    List.iter (fun (k, v) -> Hashtbl.add table k v)
      [ "array", ARRAY
      ; "dec", DEC
      ; "else", ELSE
      ; "goto", GOTO
      ; "halt", HALT
      ; "if", IF
      ; "inc", INC
      ; "match", SWITCH (* TODO: deprecate *)
      ; "switch", SWITCH
      ; "var", VAR
      ; "while", WHILE ];
    fun id -> (try Hashtbl.find table id with Not_found -> ID id)
}

let id = ['a'-'z' 'A'-'Z'] ['a'-'z' 'A'-'Z' '0'-'9']*
let num = ['0'-'9']+
let ws = [' ' '\t' '\r']+

rule token = parse
  | ws { token lexbuf }
  | "//" [^ '\n']* { token lexbuf }
  | "||" { OR }
  | "&&" { AND }
  | "==" { EQ }
  | "!=" { NEQ }
  | ":=" { GET }
  | "++" { INC }
  | "--" { DEC }
  | '[' { LB }
  | '{' { LC }
  | '(' { LP }
  | ']' { RB }
  | '}' { RC }
  | ')' { RP }
  | ',' { COMMA }
  | ':' { COLON }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | '"' (id as x) '"' { SYM x }
  | id as x { keyword x }
  | num as x { NUM (Scanf.sscanf x "%d" (fun x->x)) }
  | eof { EOF }
  | _ { raise Error }

{
}

