open Format
open Std

type label = string
type identifier = string

type lvalue =
  | Var of identifier
  | Arr of identifier * value list

and rvalue =
  | Len of lvalue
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

(* TODO: check for repeated labels; check that goto labels exist *)
let check { ram_declarations; ram_body } =
  let err e f =
    fprintf str_formatter "mismatched types: %a and %a" pp_type e pp_type f;
    raise (Error (flush_str_formatter ())) in
  let undecl x =
    raise (Error ("undeclared "^x)) in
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
  let command = function
    | CmdAssignment (l, r) -> let t = fresh_tv () in lvalue t l; value t r
    | CmdInc l | CmdDec l -> lvalue TNat l
    | _ -> () in
  List.iter command ram_body

