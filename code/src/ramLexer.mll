{
  open RamParser

  let keyword =
    let table = Hashtbl.create 53 in
    List.iter (fun (k, v) -> Hashtbl.add table k v)
      [ "array", ARRAY
      ; "dec", DEC
      ; "halt", HALT
      ; "if", IF
      ; "inc", INC
      ; "len", LEN
      ; "match", MATCH
      ; "var", VAR
      ; "while", WHILE ];
    fun id -> (try Hashtbl.find table id with Not_found -> ID id)
}

let id = ['a'-'z' 'A'-'Z']+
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
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | id as x { keyword x }
  | num as x { NUM (Scanf.sscanf x "%d" (fun x->x)) }
  | eof { EOF }
  | _ { raise Error }

{
}

