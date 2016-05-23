open Format
open Std

let todo () = failwith "todo"

let print_ram rfn cfg =
  let ppe f s = fprintf f " %s" s in
  let pp f (l, rs) = fprintf f "%s ::= %a@\n" l (pp_list ppe) rs in
  printf "@[%a@]" (pp_list pp) cfg;
  let cnf = Cfg.normalize cfg in
  let p1 f (l, r) = fprintf f "@\n%s ::= %s" l r in
  let p2 f (l, (r1, r2)) = fprintf f "@\n%s ::= %s %s" l r1 r2 in
  printf "@\n@[<2>normalized";
  printf "@\nhas_empty: %b" cnf.Cfg.cnf_has_emptyword;
  printf "@\nstarts: %a" (pp_list_sep " " pp_string) cnf.Cfg.cnf_starts;
  printf "@\n@[<2>binary:%a@]" (pp_list p2) cnf.Cfg.cnf_binary_rules;
  printf "@\n@[<2>unary:%a@]" (pp_list p1) cnf.Cfg.cnf_unary_rules;
  printf "@]@\n"

let convert fn =
  try
    let cfg = Helper.parse_cfg fn in
    let rfn = change_suffix ".cfg" ".ram" fn in
    print_ram rfn cfg
  with
    | Helper.Parsing_failed m ->
        eprintf "@[%s: parsing failed: %s@." fn m
    | Failure m ->
        eprintf "@[%s: failure: %s @." fn m
    | _ ->
        eprintf "@[%s: unexpected exception@." fn

let () =
  Arg.parse [] convert "usage: cyk_of_cfg LISTOF_CFGFILES"

