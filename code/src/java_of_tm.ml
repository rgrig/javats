open Format
open Std

module T = TuringMachine

let q_make xs = (xs, [])
let q_push (xs, ys) x = (xs, x :: ys)
let q_pop n (xs, ys) =
  let rec f zs xs ys n = match xs, ys, n with
    | _, _, 0 -> (List.rev zs, (xs, ys))
    | [], [], _ -> (List.rev zs, ([], []))
    | [], ys, n -> f zs (List.rev ys) [] n
    | x :: xs, ys, n -> f (x :: zs) xs ys (n - 1) in
  f [] xs ys n

let sup x = "?super " ^ x
let mk x y = sprintf "%s<%s>" x y
let mks x y = mk x @@ sup @@ y
let mkn l x = mks l @@ mks "N" @@ x
let mkl l = mkn ("L"^l)
let mkls = List.fold_right mkl

let get_Qnames pre tm =
  List.map ((^) pre) tm.T.states

let get_QLnames = get_Qnames "QL"
let get_QRnames = get_Qnames "QR"
let get_QLRnames = get_Qnames "QLR"
let get_QRLnames = get_Qnames "QRL"
let get_QWLnames = get_Qnames "QWL"
let get_QWRnames = get_Qnames "QWR"

let get_Qnames_all tm =
  get_QLnames tm
  @ get_QRnames tm
  @ get_QLRnames tm
  @ get_QRLnames tm
  @ get_QWLnames tm
  @ get_QWRnames tm

let get_Lnames tm =
  List.map ((^) "L") tm.T.alphabet

let get_all_unary_names tm =
  [ "N"; "E"; "ML"; "MR" ]
  @ get_Qnames_all tm
  @ get_Lnames tm

let pp_body c f tm =
  let p f n =
    fprintf f "@\n%s<?super %s> %s() {return null;}" n c n in
  let pn f (n1,n2) =
    fprintf f "@\nC%s<?super N<?super %s>> %s() {return null;}" n1 c n2 in
  fprintf f "%a" (pp_list p) (["N"; "E"] @ get_Qnames_all tm);
  let mkp n = ("L"^n, n) in
  let ls = ("ML", "ML") :: ("MR", "MR") :: List.map mkp tm.T.alphabet in
  fprintf f "%a" (pp_list pn) ls

let pp_builder f tm =
  let p f n =
    fprintf f "@\nabstract %s %s();" (mk "Builder" @@ mks n "x") n in
  let pn f (n1,n2) =
    fprintf f "@\nabstract %s %s();" (mk "Builder" @@ mks n1 @@ mks "N" "x") n2 in
  let mkp n = ("L"^n, n) in
  let ls = ("ML", "ML") :: ("MR", "MR") :: List.map mkp tm.T.alphabet in
  fprintf f "@\n@[<2>abstract class Builder<x> {";
  fprintf f "@\nabstract x build();";
  fprintf f "%a" (pp_list p) (["N"; "E"] @ get_Qnames_all tm);
  fprintf f "%a" (pp_list pn) ls;
  fprintf f "@]@\n}"


(* NOTE: Adds auxiliary interfaces to get around Java's limit on the size of
signatures. *)
let inheritance_limit = 128
let pp_interface f (c, ps, tm) =
  if ps = [] then
    fprintf f "@\ninterface %s<x> {}" c
  else begin
    let pp cc ps =
      let po f x = fprintf f "@\n%s" x in
      fprintf f "@\n@[<2>interface %s<x> extends%a {}@]"
        cc (pp_list_sep "," po) ps in
    let name =
      let n = ref (-1) in
      fun () -> incr n; sprintf "%s_%d" c !n in
    let rec loop q =
      assert (inheritance_limit >= 2);
      let ps, q = q_pop inheritance_limit q in
      if List.length ps < inheritance_limit then ps else begin
        let cc = name () in
        pp cc ps;
        loop (q_push q (cc^"<x>"))
      end in
    pp c (loop (q_make ps))
  end

let pp_q_w d1 d2 tm f c =
  let p1 = mk ("M"^d1) @@ mks "N" @@ mks ("Q"^d1^c) @@ "x" in
  let p2 =  mk ("M"^d2) @@ mks "N" @@ mk ("QW"^d1^c) @@ mks ("M"^d2) @@ mks "N" @@ "x" in
  let p3 a =
    mk ("L"^a) @@ mks "N" @@ mks ("QW"^d1^c) @@ mks ("L"^a) @@ mks "N" @@ "x" in
  let p4 =
    if c = T.halt_state then
      mk "E" @@ mks "E" @@ "Z"
    else
      mk "E" @@ mks ("Q"^d1^d2^c) @@ mks "N" @@ "x" in
  let ps = p1 :: p2 :: p4 :: List.map p3 tm.T.alphabet in
  pp_interface f ("QW"^d1^c, ps, tm)

(* XXX
let pp_q d1 d2 tm f c =
  let desc = function
    | T.Left -> "L"
    | T.Stay -> "S"
    | T.Right -> "R" in
  let get_p acc (oq, ol, nq, nl, d) =
    if oq <> c then acc
    else (begin
      let pre p =
        let p =
          if ol = T.hash_letter
          then mks ("L"^ol) @@ mks "N" @@ p
          else p in
        mk ("L"^ol) @@ mks "N" @@ mks ("QW"^d1^nq) @@ p in
      if desc d = d1 then
        pre @@ mks ("M"^d1) @@ mks "N" @@ mks ("L"^nl) @@ mks "N" @@ "x"
      else if desc d = "S" then
        pre @@ mks ("M"^d2) @@ mks "N" @@ mks ("L"^nl) @@ mks "N" @@ "x"
      else
        pre @@ mks ("L"^nl) @@ mks "N" @@ mks ("M"^d2) @@ mks "N" @@ "x"
    end :: acc) in
  let ps = List.fold_left get_p [] tm.T.transitions in
  pp_interface f ("Q"^d1^c, ps, tm)
*)

let pp_q d1 d2 tm f c =
  let desc = function
    | T.Left -> "L"
    | T.Stay -> "S"
    | T.Right -> "R"
    | T.Goto _ -> todo () in
  let get_p acc
    { T.old_state = oq; old_letter = ol
    ; new_state = nq; new_letters = nls
    ; movement }
  =
    if oq <> c then acc
    else (begin
      let pre p =
        let p = if ol = T.hash_letter then mkl ol p else p in
        mk ("L"^ol) @@ mks "N" @@ mks ("QW"^d1^nq) @@ p in
      if desc movement = d1 then
        pre @@ mkn ("M"^d1) @@ mkls nls @@ "x"
      else if desc movement = "S" then
        (assert (List.length nls = 1); pre @@ mkn ("M"^d2) @@ mkls nls  @@ "x")
      else
        pre @@ mkls nls @@ mkn ("M"^d2) @@ "x"
    end :: acc) in
  let ps = List.fold_left get_p [] tm.T.transitions in
  pp_interface f ("Q"^d1^c, ps, tm)

let pp_q_wl = pp_q_w "L" "R"
let pp_q_wr = pp_q_w "R" "L"
let pp_q_l = pp_q "L" "R"
let pp_q_r = pp_q "R" "L"

let pp_q_lr tm f c =
  pp_interface f ("QLR"^c, [], tm)

let pp_q_rl tm f c =
  pp_interface f ("QRL"^c, [], tm)

let pp_z f tm = fprintf f "@\ninterface Z {}"
let pp_n f tm = pp_interface f ("N", [], tm)
let pp_ml f tm = pp_interface f ("ML", [], tm)
let pp_mr f tm = pp_interface f ("MR", [], tm)

let pp_e f tm =
  let mk_l x =
    mk ("QLR"^x) @@ mks "N" @@ mks ("QWR"^x) @@ mks "E" @@ mks "E" "x" in
  let mk_r x =
    mk ("QRL"^x) @@ mks "N" @@ mks ("QWL"^x) @@ mks "E" @@ mks "E" "x" in
  let ps = List.map mk_l tm.T.states @ List.map mk_r tm.T.states in
  pp_interface f ("E", ps, tm)

let pp_qs f tm =
  let cs = tm.T.states in
  fprintf f "%a%a%a%a%a%a"
    (pp_list (pp_q_wl tm)) cs
    (pp_list (pp_q_wr tm)) cs
    (pp_list (pp_q_l tm)) cs
    (pp_list (pp_q_r tm)) cs
    (pp_list (pp_q_lr tm)) cs
    (pp_list (pp_q_rl tm)) cs

let pp_ls f tm =
  let p f c = pp_interface f ("L"^c, [], tm) in
  fprintf f "%a" (pp_list p) tm.T.alphabet

let pp_tm f tm =
  fprintf f "%a%a%a%a%a%a%a%a@\n"
    pp_z tm
    pp_n tm
    pp_e tm
    pp_ml tm
    pp_mr tm
    pp_qs tm
    pp_ls tm
    pp_builder tm

let print_java fn tm =
  let oc = open_out fn in
  let f = formatter_of_out_channel oc in
  fprintf f "@[%a@]@?" pp_tm tm;
  close_out_noerr oc

let convert fn =
  try
    let tm = Helper.parse_tm fn in
    let jfn = change_suffix ".tm" ".java" fn in
    print_java jfn tm
  with
    | Helper.Parsing_failed m ->
        eprintf "@[%s: parsing failed: %s@." fn m
    | T.Typecheck m ->
        eprintf "@[%s: typecheck error: %s@." fn m
    | Failure m ->
        eprintf "@[%s: failure: %s @." fn m
    | _ ->
        eprintf "@[%s: unexpected exception@." fn

let () =
  Arg.parse [] convert "usage: java_of_tm TM_FILE_LIST"

