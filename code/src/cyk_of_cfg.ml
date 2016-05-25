open Format
open Std

let todo () = failwith "todo"

let pp_init_loop get_id f rules =
  fprintf f "@\ni := 0";
  fprintf f "@\n@[<2>while i != n {";
  fprintf f "@\n@[<2>match input[i] {";
  let one (l, r) =
    fprintf f "@\n%s { cyk[0][i][%d] := 1 }" r (get_id l) in
  List.iter one rules;
  fprintf f "@]@\n}";
  fprintf f "@\n++i";
  fprintf f "@]@\n}"

let print_ram rfn cfg =
  let cnf = Cfg.normalize cfg in
  Cfg.pp_cnf cnf;
  let id_of_nt = Hashtbl.create 101 in
  let get_id = Hashtbl.find id_of_nt in
  let register_nt nt =
    if not (Hashtbl.mem id_of_nt nt) then
      Hashtbl.add id_of_nt nt (Hashtbl.length id_of_nt) in
  let register_rule_nts (l, (r1, r2)) =
    register_nt l; register_nt r1; register_nt r2 in
  List.iter (fun (l, _) -> register_nt l) cnf.Cfg.cnf_unary_rules;
  List.iter register_rule_nts cnf.Cfg.cnf_binary_rules;
  printf "@[<2>";
  printf "@\nconst n = len(Input)";
  printf "@\nvar cyk : array[n,n,%d] nat" (Hashtbl.length id_of_nt);
  printf "@\nvar i : nat";
  printf "%a" (pp_init_loop get_id) cnf.Cfg.cnf_unary_rules;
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

