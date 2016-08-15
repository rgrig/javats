(* Some generic utilities. Unlike util.ml, this module also depends on
  non-standard modules. *)

open Format

exception Parsing_failed of string

module type PARSER = sig
  exception Error
end

let parse (module P : PARSER) go fn =
  let f = open_in fn in
  let lexbuf = Lexing.from_channel f in
  try
    let r = go lexbuf in
    close_in_noerr f;
    r
  with
    | P.Error ->
        (match Lexing.lexeme_start_p lexbuf with
        { Lexing.pos_lnum=line; Lexing.pos_bol=c0;
          Lexing.pos_fname=_; Lexing.pos_cnum=c1} ->
            let msg = sprintf "@[%s:%d:%d: parse error@]" fn line (c1-c0+1) in
            raise (Parsing_failed msg))

let parse_tm =
  parse
    (module TuringMachineParser)
    (TuringMachineParser.machine TuringMachineLexer.token)

let parse_cfg =
  parse
    (module CfgParser)
    (CfgParser.rule_list CfgLexer.token)

let parse_simper =
  parse
    (module SimperParser)
    (SimperParser.machine SimperLexer.token)
