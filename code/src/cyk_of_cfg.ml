open Format
open Std

(* TODO: Update this to build a [Simper.machine], and then call [Simper.pp]. *)
(* TODO: Update this to correspond to the paper; i.e., two loops. *)

let debug = false

let pp_init_loop get_id f rules =
  fprintf f "@\ni := 0";
  fprintf f "@\n@[<2>while i != n {";
  fprintf f "@\n@[<2>switch input[i] {";
  let one (l, r) =
    fprintf f "@\n\"%s\" { cyk[0,i,%d] := 1 }" r (get_id l) in
  List.iter one rules;
  fprintf f "@]@\n}";
  fprintf f "@\n++i";
  fprintf f "@]@\n}"

let pp_main_loop get_id f rules =
  fprintf f "@\nk := 1";
  fprintf f "@\niLim := n";
  fprintf f "@\n@[<2>while k != n {";
  fprintf f "@\ni := 0";
  fprintf f "@\n--iLim";
  fprintf f "@\n@[<2>while i != iLim {";
  fprintf f "@\nj := 0";
  fprintf f "@\njj := k";
  fprintf f "@\n--jj";
  fprintf f "@\nii := i";
  fprintf f "@\n++ii";
  fprintf f "@\n@[<2>while j != k {";
  let one (l, (r1, r2)) =
    fprintf f "@\nif cyk[j,i,%d]==1 && cyk[jj,ii,%d]==1 { cyk[k,i,%d] := 1 }"
      (get_id r1) (get_id r2) (get_id l)
  in
  List.iter one rules;
  fprintf f "@\n++j";
  fprintf f "@\nif jj != 0 { --jj }";
  fprintf f "@\n++ii";
  fprintf f "@]@\n}";
  fprintf f "@\n++i";
  fprintf f "@]@\n}";
  fprintf f "@\n++k";
  fprintf f "@]@\n}"

let pp_check get_id f starts =
  fprintf f "@\n--n";
  let one t =
    fprintf f "@\nif cyk[n,0,%d]==1 { halt }" (get_id t) in
  List.iter one starts

let pp_cnf id_of_nt f cnf =
  let get_id = Hashtbl.find id_of_nt in
  fprintf f "@\nvar i, ii, iLim, j, jj, k, cyk";
  if cnf.Cfg.cnf_has_emptyword then
    fprintf f "@\nif n == 0 { halt }";
  fprintf f "@\ncyk := array[n,n,%d](0)" (Hashtbl.length id_of_nt);
  fprintf f "%a" (pp_init_loop get_id) cnf.Cfg.cnf_unary_rules;
  fprintf f "%a" (pp_main_loop get_id) cnf.Cfg.cnf_binary_rules;
  fprintf f "%a" (pp_check get_id) cnf.Cfg.cnf_starts;
  fprintf f "@\n"

let print_ram rfn cfg =
  let cnf = Cfg.normalize cfg in
  if debug then Cfg.pp_cnf cnf;
  let id_of_nt = Hashtbl.create 101 in
  let register_nt nt =
    if not (Hashtbl.mem id_of_nt nt) then
      Hashtbl.add id_of_nt nt (Hashtbl.length id_of_nt) in
  let register_rule_nts (l, (r1, r2)) =
    register_nt l; register_nt r1; register_nt r2 in
  List.iter (fun (l, _) -> register_nt l) cnf.Cfg.cnf_unary_rules;
  List.iter register_rule_nts cnf.Cfg.cnf_binary_rules;
  let out = open_out rfn in
  fprintf (formatter_of_out_channel out) "@[%a@]" (pp_cnf id_of_nt) cnf;
  close_out_noerr out

let convert fn =
  try
    let cfg = Helper.parse_cfg fn in
    let rfn = change_suffix ".cfg" ".cyk.simper" fn in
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

