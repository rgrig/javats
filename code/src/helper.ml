(* Some generic utilities. Unlike util.ml, this module also depends on
  non-standard modules. *)

open Format

exception Parsing_failed of string

let parse fn =
  let f = open_in fn in
  let lexbuf = Lexing.from_channel f in
  try
    let r = TuringMachineParser.machine TuringMachineLexer.token lexbuf in
    close_in_noerr f;
(* XXX    Check.properties fn r; *)
    r
  with
    | TuringMachineParser.Error ->
        (match Lexing.lexeme_start_p lexbuf with
        { Lexing.pos_lnum=line; Lexing.pos_bol=c0;
          Lexing.pos_fname=_; Lexing.pos_cnum=c1} ->
            let msg = sprintf "@[%s:%d:%d: parse error@]" fn line (c1-c0+1) in
            raise (Parsing_failed msg))
(* XXX    | Check.Error ->
        raise (Parsing_failed "some properties aren't well-formed")
*)

