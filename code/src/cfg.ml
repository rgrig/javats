open Format
open Std

type terminal = string
type nonterminal = string
type element = string (* terminal OR nonterminal *)

type rule = nonterminal * element list
type t = rule list
type cnf =
  { cnf_has_emptyword : bool
  ; cnf_starts : nonterminal list
  ; cnf_binary_rules : (nonterminal * (nonterminal * nonterminal)) list
  ; cnf_unary_rules : (nonterminal * terminal) list }

let is_nonterminal s =
  s <> ""
  && Char.code 'A' <= Char.code s.[0] && Char.code s.[0] <= Char.code 'Z'
let is_terminal s =
  s <> ""
  && Char.code 'a' <= Char.code s.[0] && Char.code s.[0] <= Char.code 'z'

let normalize (rules : t) : cnf =
  let max2arity rules =
    let rec expand acc (l, rs) = match rs with
      | [] | [_] | [_;_] -> (l, rs) :: acc
      | r :: rs ->
          let n = fresh "AUX" in expand ((l, [r; n]) :: acc) (n, rs) in
    rules >>= expand [] in
  let rm_epsilon rules = (*XXX TODO *)false, rules in
  let rm_equal_nt rules =
    let equal = Hashtbl.create 101 in
    let get_eq f l = try Hashtbl.find equal l with Not_found -> f l in
    let split rules (l, rs) = match rs with
      | [r] -> Hashtbl.replace equal l (r :: get_eq (c1 []) l); rules
      | _ -> (l, rs) :: rules in
    let rules = List.fold_left split [] rules in
    let expand (l, rs) =
      let rss = List.map (get_eq (fun x->[x])) rs in
      List.map (fun rs -> (l, rs)) (cartesian rss) in
    let rules = rules >>= expand in
    Hashtbl.find equal "START", rules in
  let add_unit_rules rules =
    let ts = Hashtbl.create 101 in
    let element r =
      assert (is_terminal r || is_nonterminal r);
      if is_terminal r then
        (Hashtbl.replace ts r (); sprintf "UNIT_%s" r)
      else r in
    let rule (l, rs) = (l, List.map element rs) in
    let rules = List.map rule rules in
    let go r () rules = (sprintf "UNIT_%s" r, [r]) :: rules in
    Hashtbl.fold go ts rules in
  let split rules =
    let rec go (nts, ts) (l, rs) = match rs with
      | [x] when is_terminal x -> (nts, (l, x):: ts)
      | [x; y] -> ((l, (x, y)) :: nts, ts)
      | _ -> (nts,ts) (* XXX assert false *) in
    List.fold_left go ([], []) rules in

  let rules = max2arity rules in
  let cnf_has_emptyword, rules = rm_epsilon rules in
  let cnf_starts, rules = rm_equal_nt rules in
  let rules = add_unit_rules rules in
  let cnf_binary_rules, cnf_unary_rules = split rules in
  { cnf_has_emptyword
  ; cnf_starts
  ; cnf_binary_rules
  ; cnf_unary_rules }

