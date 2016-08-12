open Format
open Std

type label = string
type identifier = string

type lvalue =
  | Var of identifier
  | Arr of identifier * value list

and rvalue =
  | Len of lvalue (* TODO: remove; introduce special var n == len(input) *)
  | ConstArr of value list * value (* sizes, then init value *)
  | ConstNum of int
  | ConstSym of string

and value =
  | L of lvalue
  | R of rvalue

type binpred = PredEq | PredNeq
type bool_binop = OpOr | OpAnd

type condition =
  | CondAtom of value * binpred * value
  | CondOp of condition * bool_binop * condition

type command =
  | CmdLabel of label
  | CmdGoto of label
  | CmdAssignment of lvalue * value
  | CmdIf of condition * command list * command list
  | CmdWhile of condition * command list
  | CmdMatch of value * (value * command list) list
  | CmdInc of lvalue
  | CmdDec of lvalue
  | CmdHalt

type machine =
  { ram_declarations : identifier list
  ; ram_body : command list }

exception Error of string

type ram_type =
  | TVar of string
  | TSym
  | TNat
  | TArr of int * ram_type
  | TBool

let rec pp_type f = function
  | TVar x -> fprintf f "%s" x
  | TSym -> fprintf f "sym"
  | TNat -> fprintf f "nat"
  | TArr (n, t) -> fprintf f "(array %d %a)" n pp_type t
  | TBool -> fprintf f "bool"

let input = "input"
let n = "n"

(* TODO: check for repeated labels; check that goto labels exist *)
let check { ram_declarations; ram_body } =
  let err e f =
    fprintf str_formatter "mismatched types: %a and %a" pp_type e pp_type f;
    raise (Error (flush_str_formatter ())) in
  let undecl x =
    raise (Error ("undeclared "^x)) in
  let check_repeats category xs =
    let ys = StringSet.of_list xs in
    if StringSet.cardinal ys < List.length xs then begin
      fprintf str_formatter "repeated %s (%a)"
        category (pp_list_sep " " pp_string) xs;
      raise (Error (flush_str_formatter ()))
    end in
  let labels_declared = ref [] in
  let labels_used = ref [] in
  let register x xs = xs := x :: !xs in
  let check_labels () =
    check_repeats "labels" !labels_declared;
    let ds = StringSet.of_list !labels_declared in
    let us = StringSet.of_list !labels_used in
    let bs = StringSet.diff us ds in
    StringSet.iter undecl bs in
  let fresh_tv () = TVar (fresh "a") in
  let boss = Hashtbl.create 101 in
  let rec rep t =
    try
      let u = Hashtbl.find boss t in
      let r = if u <> t then rep u else t in
      Hashtbl.replace boss t r; r
    with Not_found -> (Hashtbl.add boss t t; t) in
  let union x y =
    let x, y = (match x, y with
      | TVar _, _ -> x, y
      | _ -> if Random.bool () then x, y else y, x) in
    Hashtbl.replace boss (rep x) (rep y) in
  let rec set t1 t2 = match rep t1, rep t2 with
    | _, TVar _ | TVar _, _ | TSym, TSym | TNat, TNat | TBool, TBool ->
        union t1 t2
    | TArr (n1, u1), TArr (n2, u2) when n1 = n2 ->
        set u1 u2; union t1 t2
    | _ -> err t1 t2 in
  let id =
    let toi = Hashtbl.create 101 in
    let reg x = Hashtbl.replace toi x (fresh_tv ()) in
    List.iter reg ram_declarations;
    Hashtbl.replace toi input (TArr (1, TSym));
    fun t x ->
      (try set (Hashtbl.find toi x) t
      with Not_found -> undecl x) in
  let rec lvalue t = function
    | Var x -> id t x
    | Arr (x, vs) ->
        id (TArr (List.length vs, t)) x;
        List.iter (value TNat) vs
  and rvalue t = function
    | Len l ->
        set t TNat;
        lvalue (fresh_tv ()) l
    | ConstArr (vs, w) ->
        let tt = fresh_tv () in
        set t (TArr (List.length vs, tt));
        List.iter (value TNat) vs;
        value tt w
    | ConstNum _ ->
        set t TNat
    | ConstSym _ ->
        set t TSym
  and value t = function
    | L l -> lvalue t l
    | R r -> rvalue t r in
  let rec condition = function
    | CondAtom (v1, _, v2) -> let t = fresh_tv () in value t v1; value t v2
    | CondOp (b1, _, b2) -> condition b1; condition b2 in
  let rec command = function
    | CmdLabel l -> register l labels_declared
    | CmdGoto l -> register l labels_used
    | CmdAssignment (l, r) -> let t = fresh_tv () in lvalue t l; value t r
    | CmdIf (b, ys, ns) -> condition b; body ys; body ns
    | CmdWhile (b, ys) -> condition b; body ys
    | CmdMatch (b, ys) ->
        let t = fresh_tv () in
        let branch (v, cs) = value t v; body cs in
        value t b; List.iter branch ys
    | CmdInc l | CmdDec l -> lvalue TNat l
    | CmdHalt -> ()
  and body cs = List.iter command cs in
  check_repeats "variables" ram_declarations;
  body ram_body;
  check_labels ()

let rec pp_lvalue f = function
  | Var v -> fprintf f "%s" v
  | Arr (a, vs) -> fprintf f "%s[%a]" a (pp_list_sep "," pp_value) vs

and pp_rvalue f = function
  | Len l ->
      fprintf f "len(%a)" pp_lvalue l
  | ConstArr (vs, w) ->
      fprintf f "array[%a](%a)" (pp_list_sep "," pp_value) vs pp_value w
  | ConstNum n ->
      fprintf f "%d" n
  | ConstSym s ->
      fprintf f "\"%s\"" s

and pp_value f = function
  | L l -> pp_lvalue f l
  | R r -> pp_rvalue f r

let pp_binop f = function
  | OpAnd -> fprintf f "&&"
  | OpOr -> fprintf f "||"

let pp_binpred f = function
  | PredEq -> fprintf f "=="
  | PredNeq -> fprintf f "!="

let rec pp_condition f = function
  | CondAtom (v1, op, v2) ->
      fprintf f "%a%a%a" pp_value v1 pp_binpred op pp_value v2
  | CondOp (c1, op, c2) ->
      fprintf f "(%a %a %a)" pp_condition c1 pp_binop op pp_condition c2

let rec pp_body f cs =
  fprintf f "%a" (pp_list pp_command) cs
and pp_command f = function
  | CmdLabel l ->
      fprintf f "@\n%s:" l
  | CmdGoto l ->
      fprintf f "@\ngoto %s" l
  | CmdAssignment (l, v) ->
      fprintf f "@\n%a := %a" pp_lvalue l pp_value v
  | CmdIf (b, ys, ns) ->
      fprintf f "@\n@[<2>if %a {%a@]@\n@[<2>} else {%a@]@\n}"
        pp_condition b
        pp_body ys
        pp_body ns
  | CmdWhile (b, ys) ->
      fprintf f "@\n@[<2>while %a {%a@]@\n}" pp_condition b pp_body ys
  | CmdMatch (v, bs) ->
      fprintf f "@\n@[<2>match %a {%a@]@\n}" pp_value v (pp_list pp_branch) bs
  | CmdInc l ->
      fprintf f "@\n++%a" pp_lvalue l
  | CmdDec l ->
      fprintf f "@\n--%a" pp_lvalue l
  | CmdHalt ->
      fprintf f "@\nhalt"
and pp_branch f (w, cs) =
  fprintf f "@\n@[<2>%a {%a@]@\n}" pp_value w pp_body cs

let pp_declarations f vs =
  fprintf f "var %a" (pp_list_sep ", " pp_string) vs

let pp f { ram_declarations; ram_body } =
  fprintf f "@[%a%a@\n@]"
    pp_declarations ram_declarations
    pp_body ram_body
