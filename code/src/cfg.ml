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
  let get_def d h k = try Hashtbl.find h k with Not_found -> d in
  let max2arity rules =
    let rec expand acc (l, rs) = match rs with
      | [] | [_] | [_;_] -> (l, rs) :: acc
      | r :: rs ->
          let n = fresh "AUX" in expand ((l, [r; n]) :: acc) (n, rs) in
    rules >>= expand [] in
  let rm_epsilon rules =
    let rules_of_rhs = Hashtbl.create 101 in
    let register_rule ((l, rs) as rule) =
      let f r =
        Hashtbl.replace rules_of_rhs r (rule :: get_def [] rules_of_rhs r) in
      List.iter f rs in
    List.iter register_rule rules;
    let rec loop epsilon todo =
      if StringSet.is_empty todo then epsilon else begin
        let x = StringSet.choose todo in
        let todo = StringSet.remove x todo in
        let x_rules = get_def [] rules_of_rhs x in
        let check_rule (epsilon, todo) (l, rs) =
          if
            not (StringSet.mem l epsilon)
            && List.for_all (fun y -> StringSet.mem y epsilon) rs
          then
            (StringSet.add l epsilon, StringSet.add l todo)
          else
            (epsilon, todo) in
        let epsilon, todo = List.fold_left check_rule (epsilon, todo) x_rules in
        loop epsilon todo
      end in
    let seeds =
      let f acc = function (l, []) -> StringSet.add l acc | _ -> acc in
      List.fold_left f StringSet.empty rules in
    let epsilon = loop seeds seeds in
    let expand (l, rs) =
      let rec f = function
        | [] -> [[]]
        | r :: rs ->
            let rss = f rs in
            let pre x = List.map (fun xs -> x :: xs) in
            let qss = pre r rss in
            if StringSet.mem r epsilon then qss @ rss else qss in
      f rs >>= (function [] -> [] | rs -> [(l, rs)]) in
    let rules = rules >>= expand in
    StringSet.mem "START" epsilon, rules in
  let rm_equal_nt rules =
    let collect_nt acc (l, rs) =
      let c acc r = if is_nonterminal r then StringSet.add r acc else acc in
      List.fold_left c acc (l :: rs) in
    let all_nts = List.fold_left collect_nt StringSet.empty rules in
    let rep = Hashtbl.create 101 in
    let register_seed (l, rs) =
      let add_seed () =  Hashtbl.replace rep l (StringSet.singleton l) in
      (match rs with
        | _ :: _ :: _ -> add_seed ()
        | [r] when is_terminal r -> add_seed ()
        | [] -> assert false
        | _ -> ()) in
    List.iter register_seed rules;
    let dir = Hashtbl.create 101 in
    let rev = Hashtbl.create 101 in
    let add_pair h (a, b) =
      let old = get_def StringSet.empty h a in
      Hashtbl.replace h a (StringSet.add b old) in
    let register_unary (a, b) =
      add_pair dir (a, b);
      add_pair rev (b, a) in
    List.iter (function (l, [r]) -> register_unary (l, r) | _ -> ()) rules;
    let is_not_ntnt = function
      | (l, [r]) when is_nonterminal l && is_nonterminal r -> false
      | _ -> true in
    let rules = List.filter is_not_ntnt rules in
    let rec loop todo = if not (StringSet.is_empty todo) then begin
      let x = StringSet.choose todo in
      let todo = StringSet.remove x todo in
      let o = get_def StringSet.empty rep x in
      let f y rs = StringSet.union (get_def StringSet.empty rep y) rs in
      let n = StringSet.fold f (get_def StringSet.empty dir x) o in
      let todo =
        if StringSet.equal o n
        then todo
        else StringSet.union todo (get_def StringSet.empty rev x) in
      Hashtbl.replace rep x (StringSet.union o n);
      loop todo
    end in
    loop all_nts;
    let expand (l, rs) =
      let get x =
        if is_terminal x
        then [x]
        else StringSet.elements (Hashtbl.find rep x) in
      let rss = List.map get rs in
      List.map (fun rs -> (l, rs)) (cartesian rss) in
    let rules = rules >>= expand in
    StringSet.elements (get_def StringSet.empty rep "START"), rules in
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
      | _ -> eprintf "@[ ->%a<- @." (pp_list pp_string) rs; assert false in
    List.fold_left go ([], []) rules in

  let rules = max2arity rules in
  let cnf_has_emptyword, rules = rm_epsilon rules in
  let rules = add_unit_rules rules in
  let cnf_starts, rules = rm_equal_nt rules in
  let cnf_binary_rules, cnf_unary_rules = split rules in
  { cnf_has_emptyword
  ; cnf_starts
  ; cnf_binary_rules
  ; cnf_unary_rules }

(* DBG *)
let pp cfg =
  let ppe f s = fprintf f " %s" s in
  let pp f (l, rs) = fprintf f "%s ::= %a@\n" l (pp_list ppe) rs in
  printf "@[%a@]" (pp_list pp) cfg

(* DBG *)
let pp_cnf cnf =
  let p1 f (l, r) = fprintf f "@\n%s ::= %s" l r in
  let p2 f (l, (r1, r2)) = fprintf f "@\n%s ::= %s %s" l r1 r2 in
  printf "@\n@[<2>normalized";
  printf "@\nhas_empty: %b" cnf.cnf_has_emptyword;
  printf "@\nstarts: %a" (pp_list_sep " " pp_string) cnf.cnf_starts;
  printf "@\n@[<2>binary:%a@]" (pp_list p2) cnf.cnf_binary_rules;
  printf "@\n@[<2>unary:%a@]" (pp_list p1) cnf.cnf_unary_rules;
  printf "@]@\n"

