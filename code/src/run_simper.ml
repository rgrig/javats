open Format
open Std

module S = Simper

let debug = false

type value =
  | VSym of string
  | VNat of int
  | VBool of bool
  | VArr of int list * value array

let check_value = function
  | VNat x when x < 0 ->
      eprintf "@[WARN: Negative value %d. tm_of_simper will fail.@]@\n@?" x
  | _ -> () (* TODO: add more checks *)

let rec pp_value f = function
  | VSym s -> fprintf f "\"%s\"" s
  | VNat n -> fprintf f "%d" n
  | VBool b -> fprintf f "%b" b
  | VArr (ds, a) ->
      fprintf f "array[%a]{%a}"
        (pp_list_sep "," pp_int) ds
        (pp_list_sep " " pp_value) (Array.to_list a)

let tc_err () =
  failwith "INTERNAL: type checker missed a problem"
  (* TODO: actually, type checker *will* miss initializations that come after
  use, I think*)

let sym = function VSym x -> x | _ -> tc_err ()
let nat = function VNat x -> x | _ -> tc_err ()
let bol = function VBool x -> x | _ -> tc_err ()
let arr = function VArr (ds, a) -> (ds, a) | _ -> tc_err ()

let read_input () =
  let rec loop ss =
    let s = Scanf.scanf "%s " (fun x->x) in
    if s <> "" then loop (s :: ss) else List.rev ss in
  let r = loop [] in
  if debug then printf "@[INPUT: %a@]@\n" (pp_list_sep " " pp_string) r;
  r

let interpret fn =
  let ram = Helper.parse_simper fn in
  S.check ram;
  let memory = Hashtbl.create 101 in
  let mem_init x = Hashtbl.replace memory x (VNat 0) in
  let read x =
    if debug then printf "@[read %s@]@\n" x;
    try Hashtbl.find memory x
    with Not_found -> failwith ("INTERNAL: "^x^" not in memory") in
  List.iter mem_init ram.S.ram_declarations;
  let ss = Array.of_list @@ List.map (fun x -> VSym x) @@ read_input () in
  Hashtbl.replace memory S.input (VArr ([Array.length ss], ss));
  Hashtbl.replace memory S.n (VNat (Array.length ss));
  let aindex dimensions indices =
    let pp f x = fprintf f " %d" x in
    if debug then printf "@[aindex%a@]@\n" (pp_list pp) indices;
    let ps = List.combine dimensions indices in
    let f (d, i) (size, ii) = (d * size, ii + i * size) in
    let _, r = List.fold_right f ps (1, 0) in
    r in
  let body_by_label =
    let bbl = Hashtbl.create 101 in
    let rec collect zs = function
      | [] -> ()
      | S.CmdLabel l :: cs -> Hashtbl.add bbl l (cs @ zs)
      | S.CmdIf (_, ys, ns) :: ds ->
          collect (ds @ zs) ys;
          collect (ds @ zs) ns;
          collect zs ds
      | (S.CmdWhile (_, cs) :: ds) as es -> collect (es @ zs) cs; collect zs ds
      | S.CmdSwitch (_, bs) :: ds -> List.iter (collect_branch (ds @ zs)) bs
      | _ :: cs -> collect zs cs
    and collect_branch zs (_, cs) = collect zs cs in
    collect [] ram.S.ram_body;
    Hashtbl.find bbl
  in
  let rec eval = function
    | S.L (S.Var x) -> read x
    | S.L (S.Arr (x, es)) ->
        let vs = List.map nat @@ List.map eval @@ es in
        let ds, a = arr (read x) in
        a.(aindex ds vs)
    | S.R (S.ConstArr (es, d)) ->
        let vs = List.map nat @@ List.map eval @@ es in
        let size = List.fold_left ( * ) 1 vs in
        VArr (vs, Array.make size (eval d))
    | S.R (S.ConstNum n) ->
        assert (n >= 0);
        VNat n
    | S.R (S.ConstSym s) ->
        VSym s
  in
  let rec eval_cond = function
    | S.CondAtom (a, S.PredEq, b) ->
        let va, vb = eval a, eval b in
        let r = va = vb in
        if debug then printf "@[Equal? %a %a %b@]@\n" pp_value va pp_value vb r;
        r
    | S.CondAtom (a, S.PredNeq, b) -> eval a <> eval b
    | S.CondOp (a, S.OpOr, b) -> eval_cond a || eval_cond b
    | S.CondOp (a, S.OpAnd, b) -> eval_cond a && eval_cond b in
  let write x v =
    if debug then printf "@[%s := %a@]@\n" x pp_value v;
    check_value v;
    Hashtbl.replace memory x v in
  let write_arr x is v =
    let is = List.map nat is in
    let ds, a = arr (read x) in
    let i = aindex ds is in
    if debug then
      printf "@[%s[%a] := %a@]@\n" x (pp_list_sep "," pp_int) is pp_value v;
    check_value v;
    a.(i) <- v in
  let change_nat f x =
    let xv = nat (read x) in
    let yv = f xv in
    if debug then printf "@[%s := %d (was %d)@]@\n" x yv xv;
    check_value (VNat yv);
    Hashtbl.replace memory x (VNat yv) in
  let change_arr f x es =
    let vs = List.map nat @@ List.map eval es in
    let ds, a = arr (read x) in
    let i = aindex ds vs in
    let ov = nat a.(i) in
    let nv = f ov in
    if debug then begin
      printf "@[%s[%a] := %d@ (was %d)]@\n"
        x (pp_list_sep "," pp_int) vs nv ov
    end;
    check_value (VNat nv);
    a.(i) <- VNat nv in
  let rec body = function
    | [] -> printf "STUCK@\n"
    | S.CmdLabel _ :: cs ->
        body cs
    | S.CmdGoto l :: _ ->
        body (body_by_label l)
    | S.CmdAssignment (S.Var x, r) :: cs ->
        write x (eval r);
        body cs
    | S.CmdAssignment (S.Arr (x, es), r) :: cs ->
        write_arr x (List.map eval es) (eval r);
        body cs
    | S.CmdIf (b, ys, ns) :: cs ->
        body ((if (eval_cond b) then ys else ns) @ cs)
    | (S.CmdWhile (b, ys) :: cs) as ds ->
        let y = eval_cond b in
        let cs = if y then ys @ ds else cs in
        body cs
    | S.CmdSwitch (v, bs) :: cs ->
        let vv = eval v in
        let rec go = function
          | [] -> body cs
          | (w, ys) :: bs ->
              let ww = eval w in
              if debug then
                printf "@[switch? %a %a %b@]@\n" pp_value vv pp_value ww (vv=ww);
              if vv = ww then body (ys @ cs) else go bs in
        go bs
    | S.CmdInc (S.Var x) :: cs ->
        change_nat succ x;
        body cs
    | S.CmdInc (S.Arr (x, es)) :: cs ->
        change_arr succ x es;
        body cs
    | S.CmdDec (S.Var x) :: cs ->
        change_nat pred x;
        body cs
    | S.CmdDec (S.Arr (x, es)) :: cs ->
        change_arr pred x es;
        body cs
    | S.CmdHalt :: _ -> printf "HALT@\n"
  in
  body ram.S.ram_body

let () =
  (* TODO: add -v flag, which turns on some output about what is interpreted *)
  if Array.length Sys.argv <> 2 then
    printf "@[usage: echo \"TAPE\" | %s SIMPER@." Sys.argv.(0)
  else begin
    printf "@[";
    interpret Sys.argv.(1);
    printf "@."
  end

