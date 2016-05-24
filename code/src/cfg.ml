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
    let get_def d h k = try Hashtbl.find h k with Not_found -> d in
    let collect_nt acc (l, rs) =
      let c acc r = if is_nonterminal r then StringSet.add r acc else acc in
      List.fold_left c acc (l :: rs) in
    let all_nts = List.fold_left collect_nt StringSet.empty rules in
    let rep = Hashtbl.create 101 in
    let register_seed (l, rs) =
      let add_seed x = Hashtbl.replace rep x (StringSet.singleton x) in
      (match rs with _ :: _ :: _ -> add_seed l | _ -> ());
      let it r = if is_terminal r then add_seed r in
      List.iter it rs in
    List.iter register_seed rules;
    let dir = Hashtbl.create 101 in
    let rev = Hashtbl.create 101 in
    let add_pair h (a, b) =
      let old = get_def StringSet.empty h a in
      Hashtbl.replace h a (StringSet.add b old) in
    let register_ntnt (a, b) =
      add_pair dir (a, b);
      add_pair rev (b, a) in
    let split rules = function
      | (l, [r]) when is_nonterminal l && is_nonterminal r ->
          register_ntnt (l, r); rules
      | other -> other :: rules in
    let rules = List.fold_left split [] rules in
    let rec loop todo = if not (StringSet.is_empty todo) then begin
      let x = StringSet.choose todo in
      let todo = StringSet.remove x todo in
      let o = get_def StringSet.empty rep x in
      let f y rs = StringSet.union (get_def StringSet.empty rep y) rs in
      let n = StringSet.fold f (get_def StringSet.empty dir x) StringSet.empty in
      let todo =
        if StringSet.is_empty n
        then todo
        else StringSet.union todo (get_def StringSet.empty rev x) in
      Hashtbl.replace rep x (StringSet.union o n);
      loop todo
    end in
    loop all_nts;
    let expand (l, rs) =
      let rss = List.map (Hashtbl.find rep) rs in
      let rss = List.map StringSet.elements rss in
      List.map (fun rs -> (l, rs)) (cartesian rss) in
    let rules = rules >>= expand in
    StringSet.elements (Hashtbl.find rep "START"), rules in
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

