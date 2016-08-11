open Format
open Std

module T = TuringMachine

(* TODO: use camelCase only for transformer/branch/join, consistently *)
(* TODO: some mechanism for "local" marks:
  it' difficult to track which function uses which marks;
  or, at least, a mechanism to track which marks are 'in use',
  so that improper reuse is signaled *)

let condition_lhs = "conditionLhs"
let condition_rhs = "conditionRhs"

(* Marks must start with "Mark"; see [isMark] *)
let left = sprintf "MarkLeft%s"
let right = sprintf "MarkRight%s"
let source_mark = "MarkSource"
let target_mark = "MarkTarget"
let begin_mark = "MarkBegin"
let end_mark = "MarkEnd"
let repeat_mark = "MarkRepeat"
let condition_lhs_mark = "MarkCondLhs"
let condition_rhs_mark = "MarkCondRhs"
let array_left i = sprintf "MarkALeft%d" i
let array_right i = sprintf "MarkARight%d" i


let stuck_state = "stuckState"

let add_alphabet tm ram =
  let add f x = StringSet.add @@ f x in
  let rec indices n vs acc = match vs with
    | [] -> acc
    | _ :: vs ->
        indices (n + 1) vs
        @@ add array_left n @@ add array_right n
        @@ acc in
  let rec rvalue v acc = match v with
    | Ram.ConstArr (vs, w) -> indices 0 vs @@ value w @@ acc
    | Ram.ConstSym x -> StringSet.add x @@ acc
    | _ -> acc
  and lvalue v acc = match v with
    | Ram.Arr (_, vs) -> indices 0 vs @@ acc
    | _ -> acc
  and value v acc = match v with
    | Ram.L v -> lvalue v acc
    | Ram.R v -> rvalue v acc in
  let rec condition b acc = match b with
    | Ram.CondAtom (v1, _, v2) -> value v1 @@ value v2 @@ acc
    | Ram.CondOp (b1, _, b2) -> condition b1 @@ condition b2 @@ acc in
  let rec command x acc = match x with
    | Ram.CmdAssignment (l, v) -> lvalue l @@ value v @@ acc
    | Ram.CmdIf (b, ys, ns) ->
        condition b
        @@ List.fold_right command ys
        @@ List.fold_right command ns
        @@ acc
    | Ram.CmdWhile (b, cs) -> condition b @@ List.fold_right command cs @@ acc
    | Ram.CmdMatch (v, bs) -> value v @@ List.fold_right branch bs @@ acc
    | Ram.CmdInc l | Ram.CmdDec l -> lvalue l @@ acc
    | _ -> acc
  and branch (v, cs) acc =
    value v @@ List.fold_right command cs @@ acc in
  let letters = List.fold_right command ram.Ram.ram_body StringSet.empty in
  let letters = List.fold_right (add left) ram.Ram.ram_declarations letters in
  let letters = List.fold_right (add right) ram.Ram.ram_declarations letters in
  let letters =
    List.fold_right StringSet.add
      [ left Ram.input; right Ram.input; array_left 0; array_right 0
      ; "b0"; "b1"
      ; source_mark; target_mark; begin_mark; end_mark
      ; repeat_mark
      ; condition_lhs_mark; condition_rhs_mark
      ; T.hash_letter ]
      letters in
  { tm with T.alphabet = StringSet.elements letters }

let add_states tm =
  let get acc { T.old_state; new_state; _ } =
    StringSet.add old_state @@ StringSet.add new_state @@ acc in
  let states = List.fold_left get StringSet.empty tm.T.transitions in
  let states = StringSet.elements states in
  { tm with T.states }

let ( & ) = (@>)
let seqs fs x = List.fold_left ( |> ) x fs
let nop x = x

type branches = { yes_branch : T.state; no_branch : T.state }
type 'a wm = ('a * T.machine)
type 'a tr = 'a -> 'a

type transformer = T.state wm tr
type branch = T.state wm -> branches wm
type join = branches wm -> T.state wm
type transformer2 = branches wm tr

(* Primitives that look inside transitions to build transformers. *) (*{{{*)

let for_each_letter mk_t tm =
  if tm.T.alphabet = [] then failwith "INTERNAL: tm must know ALL letters";
  { tm with T.transitions = List.map mk_t tm.T.alphabet @ tm.T.transitions }

let goOne movement : transformer = fun (old_state, tm) ->
  let new_state = fresh "afterGoOne" in
  let mk_t old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [old_letter]; movement } in
  (new_state, for_each_letter mk_t tm)

let goLeft : transformer = goOne T.Left
let goRight : transformer = goOne T.Right

let write l : transformer = fun (old_state, tm) ->
  let new_state = fresh "afterWrite" in
  let mk_t old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [l]; movement = T.Stay } in
  (new_state, for_each_letter mk_t tm)

let goTo movement l : transformer = fun (old_state, tm) ->
  let new_state = fresh "afterGoTo" in
  let mk_t old_letter =
    if l = old_letter
    then
      { T.old_state; old_letter
      ; new_state; new_letters = [old_letter]; movement = T.Stay }
    else
      { T.old_state; old_letter
      ; new_state = old_state; new_letters = [old_letter]; movement }
  in
  (new_state, for_each_letter mk_t tm)

let goLeftTo : T.letter -> transformer = goTo T.Left
let goRightTo : T.letter -> transformer = goTo T.Right

let substitute_letter sub movement (mark : T.letter) : transformer =
  fun (old_state, tm) ->
  let new_state = fresh "afterSub" in
  let mk_t old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = sub old_letter; movement } in
  (new_state, for_each_letter mk_t tm)

let insertOnLeft (mark : T.letter) : transformer =
  let sub old_letter = [mark; old_letter] in
  ( substitute_letter sub T.Right mark
  & goLeft )

let insertOnRight (mark : T.letter) : transformer =
  let sub old_letter = [old_letter; mark] in
  ( substitute_letter sub T.Left mark
  & goRight )

(* Letters in [yes] are deleted; letters in [no] are ignored; otherwise stuck.
In case of delete, move on the letter to the right. In case of ignore, stay.
Both [yes] and [no] are predicate on [T.letter]. *)
let maybeDelete yes no : branch = fun (old_state, tm) ->
  let yes_branch = fresh "yesDelete" in
  let no_branch = fresh "noDelete" in
  let mk_t old_letter =
    assert (not (yes old_letter && no old_letter));
    if yes old_letter then
      { T.old_state; old_letter
      ; new_state = yes_branch; new_letters = []; movement = T.Right }
    else if no old_letter then
      { T.old_state; old_letter
      ; new_state = no_branch; new_letters = [old_letter]; movement = T.Stay }
    else
      { T.old_state; old_letter
      ; new_state = stuck_state; new_letters = [old_letter]; movement = T.Stay }
  in
  ({yes_branch; no_branch}, for_each_letter mk_t tm)

let withSavedLetter
  (each : T.letter -> transformer)
  (exit : T.letter -> T.letter -> T.state)
  : T.state wm -> T.machine
= fun (old_state, tm) ->
  let save (tm, qs) old_letter =
    let new_state = fresh (sprintf "%sXX%sXX" old_state old_letter) in
    let t =
      { T.old_state; old_letter
      ; new_state; new_letters = [old_letter]; movement = T.Stay } in
    ( { tm with T.transitions = t :: tm.T.transitions }
    , (old_letter, new_state) :: qs ) in
  let cont (tm, qs) (old_letter, old_state) =
    let new_state, tm = each old_letter (old_state, tm) in
    (tm, (old_letter, new_state) :: qs) in
  let mk_t old_state saved_letter current_letter =
    { T.old_state; old_letter = current_letter
    ; new_state = exit saved_letter current_letter
    ; new_letters = [current_letter]
    ; movement = T.Stay } in
  let exit tm (old_letter, old_state) =
    for_each_letter (mk_t old_state old_letter) tm in
  let tm, qs = List.fold_left save (tm, []) tm.T.alphabet in
  let tm, qs = List.fold_left cont (tm, []) qs in
  let tm = List.fold_left exit tm qs in
  tm

let saveAndBranch
  (each : transformer)
  (exit : T.letter -> T.letter -> T.state -> T.state -> T.state)
  : branch
= fun x ->
  let each = fun _ -> each in
  let yes_branch = fresh "sabYes" in
  let no_branch = fresh "sabNo" in
  let exit = exit yes_branch no_branch in
  ({ yes_branch; no_branch }, withSavedLetter each exit x)

let saveAndDo (each : T.letter -> transformer) : transformer = fun x ->
  let new_state = fresh "afterSaveAndDo" in
  let exit _ _ = new_state in
  (new_state, withSavedLetter each exit x)


(* }}} *)

let rec concat_map_ram f xs =
  let body = concat_map_ram f in
  let branch (w, ys) = (w, body ys) in
  let command = function
    | Ram.CmdIf (b, ys, ns) -> f @@ Ram.CmdIf (b, body ys, body ns)
    | Ram.CmdWhile (b, ys) -> f @@ Ram.CmdWhile (b, body ys)
    | Ram.CmdMatch (v, bs) -> f @@ Ram.CmdMatch (v, List.map branch bs)
    | c -> f c in
  List.concat @@ List.map command xs


(* Replace CmdWhile by CmdIf, CmdGoto, CmdLabel. *)
let desugar_while { Ram.ram_declarations; ram_body } =
  let go = function
    | Ram.CmdWhile (b, cs) ->
        let l = fresh "whileLabel" in
        [ Ram.CmdLabel l
        ; Ram.CmdIf (b, cs @ [Ram.CmdGoto l], []) ]
    | c -> [c] in
  { Ram.ram_declarations; ram_body = concat_map_ram go ram_body }

(* Replace CmdMatch by CmdIf, CmdGoto, CmdLabel. *)
let desugar_match { Ram.ram_declarations; ram_body } =
  let go = function
    | Ram.CmdMatch (v, bs) ->
        let after = fresh "afterMatchLabel" in
        let f (w, cs) =
          let bl = fresh "matchBranchLabel" in
          ( Ram.CmdIf (Ram.CondAtom (v, Ram.PredEq, w), [ Ram.CmdGoto bl ], [])
          , Ram.CmdLabel bl :: cs @ [ Ram.CmdGoto after ]) in
        let xs, ys = List.split (List.map f bs) in
        xs @ List.concat ys @ [ Ram.CmdLabel after ]
    | c -> [c] in
  { Ram.ram_declarations; ram_body = concat_map_ram go ram_body }

let desugar_condition { Ram.ram_declarations; ram_body } =
  (* Just add some auxiliaries, used later when translating CmdIf. *)
  { Ram.ram_declarations = condition_lhs :: condition_rhs :: ram_declarations
  ; ram_body }

(* Ensures that arrays are only indexed by variables, and that it is safe
to reset those variables during the access, without changing the semantics.
This is achieved by introducing auxiliary variables.  WARNING: Resulting RAM
does not type-check. *)
let desugar_array { Ram.ram_declarations; ram_body } =
  let last_aux = ref 0 in
  let max_aux = ref 0 in
  let aux = sprintf "arrayAux%d" in
  let new_aux () =
    incr last_aux;
    max_aux := max !max_aux !last_aux;
    aux !last_aux in
  let reset_aux () =
   last_aux := 0 in
  let all_aux () =
    let rec loop vs n =
      if n = 0 then vs else loop (aux n :: vs) (pred n) in
    loop [] !max_aux in
  let mapm m (xs, pre) =
    let f x (xs, pre) =
      let x, pre = m (x, pre) in
      (x :: xs, pre) in
    List.fold_right f xs ([], pre) in
  let rec pluck_value (v, pre) =
    let v, pre = value (v, pre) in
    let l = Ram.Var (new_aux ()) in
    (Ram.L l, Ram.CmdAssignment (l, v) :: pre)
  and lvalue (l, pre) = match l with
    | Ram.Arr (a, vs) ->
        let vs, pre = mapm pluck_value (vs, pre) in
        (Ram.Arr (a, vs), pre)
    | l -> (l, pre)
  and rvalue (r, pre) = match r with
    | Ram.Len l ->
        let l, pre = lvalue (l, pre) in (Ram.Len l, pre)
    | Ram.ConstArr (vs, w) ->
        let vs, pre = mapm pluck_value (vs, pre) in
        let w, pre = pluck_value (w, pre) in
        (Ram.ConstArr (vs, w), pre)
    | r -> (r, pre)
  and value (v, pre) = match v with
    | Ram.L l -> let l, pre = lvalue (l, pre) in (Ram.L l, pre)
    | Ram.R r -> let r, pre = rvalue (r, pre) in (Ram.R r, pre)
  and condition (c, pre) = match c with
    | Ram.CondAtom (v1, op, v2) ->
        let v1, pre = value (v1, pre) in
        let v2, pre = value (v2, pre) in
        (Ram.CondAtom (v1, op, v2), pre)
    | Ram.CondOp (c1, op, c2) ->
        let c1, pre = condition (c1, pre) in
        let c2, pre = condition (c2, pre) in
        (Ram.CondOp (c1, op, c2), pre)
  in
  let command = function
    | Ram.CmdAssignment (l, v) ->
        let l, cs = lvalue (l, []) in
        let v, cs = value (v, cs) in
        List.rev_append cs [Ram.CmdAssignment (l, v)]
    | Ram.CmdIf (b, ys, ns) ->
        let b, cs = condition (b, []) in
        List.rev_append cs [Ram.CmdIf (b, ys, ns)]
    | Ram.CmdInc l ->
        let l, cs = lvalue (l, []) in
        List.rev_append cs [Ram.CmdInc l]
    | Ram.CmdDec l ->
        let l, cs = lvalue (l, []) in
        List.rev_append cs [Ram.CmdDec l]
    | Ram.CmdWhile _ | Ram.CmdMatch _ -> failwith "INTERNAL (mxkbyakxpf)"
    | c -> [c] in
  let command c = reset_aux (); command c in
  let ram_body = concat_map_ram command ram_body in
  let ram_declarations = all_aux () @ ram_declarations in
  { Ram.ram_declarations; ram_body = ram_body }

let add_special_variables { Ram.ram_declarations; ram_body } =
  let ram_declarations = [ Ram.input; Ram.n ] @ ram_declarations in
  { Ram.ram_declarations; ram_body }

let desugar_ram =
  desugar_while
  @> desugar_match
  @> desugar_condition
  @> desugar_array
  @> add_special_variables

let get_state_of_label { Ram.ram_declarations; ram_body } =
  let rec command x acc = match x with
    | Ram.CmdLabel l ->
        assert (not (StringMap.mem l acc)); (* typechecker should catch this *)
        StringMap.add l (sprintf "label%s" l) acc
    | Ram.CmdIf (_, ys, ns) ->
        List.fold_right command ys
        @@ List.fold_right command ns
        @@ acc
    | Ram.CmdWhile _ | Ram.CmdMatch _ -> failwith "INTERNAL (yqbfcublou)"
    | _ -> acc in
  let state_of_label = List.fold_right command ram_body StringMap.empty in
  (fun l -> StringMap.find l state_of_label)

let changeToState new_state : transformer = fun (old_state, tm) ->
  let mk_t old_letter =
    { T.old_state; old_letter
    ; new_state; new_letters = [old_letter]; movement = T.Stay } in
  (new_state, for_each_letter mk_t tm)

let ifP (p : T.letter -> bool) : branch = fun (old_state, tm) ->
  let yes_branch = fresh "thenBranch" in
  let no_branch = fresh "elseBranch" in
  let mk_t old_letter =
    if p old_letter then
      { T.old_state; old_letter
      ; new_state = yes_branch; new_letters = [old_letter]; movement = T.Stay }
    else
      { T.old_state; old_letter
      ; new_state = no_branch; new_letters = [old_letter]; movement = T.Stay }
  in
  ({ yes_branch; no_branch }, for_each_letter mk_t tm)

let ifEqual symbol : branch =
  ifP ((=) symbol)

let isBit l =
  l = "b0" || l = "b1"

let ifIsBit : branch =
  ifP isBit

let isMark =
  starts_with "Mark"

let ifIsMark : branch =
  ifP isMark

let yes_branch (t : transformer) : transformer2
= fun ({ yes_branch; no_branch }, tm) ->
  let yes_branch, tm = t (yes_branch, tm) in
  ({ yes_branch; no_branch }, tm)

let no_branch (t : transformer) : transformer2
= fun ({ yes_branch; no_branch }, tm) ->
  let no_branch, tm = t (no_branch, tm) in
  ({ yes_branch; no_branch }, tm)

let both_branches (t : transformer) : transformer2 =
  ( yes_branch t
  & no_branch t )

let not2 : transformer2 = fun ({ yes_branch; no_branch }, q) ->
  ({ yes_branch = no_branch; no_branch = yes_branch}, q)

let nop2 : transformer2 =
  (fun x -> x)

let pickYes label : join = fun ({yes_branch; no_branch}, tm) ->
  let _, tm = changeToState label (no_branch, tm) in
  (yes_branch, tm)

let pickNo label : join = fun ({yes_branch; no_branch}, tm) ->
  let _, tm = changeToState label (yes_branch, tm) in
  (no_branch, tm)

let join : join = fun ({yes_branch; no_branch}, tm) ->
  let q = fresh "join" in
  let _, tm = changeToState q (yes_branch, tm) in
  let _, tm = changeToState q (no_branch, tm) in
  (q, tm)

let deleteAndGoRight l : transformer =
  ( maybeDelete ((=) l) (c1 false)
  & join )

let deleteAndGoLeft l : transformer =
  ( deleteAndGoRight l
  & goLeft )

let deleteBit : transformer =
  ( maybeDelete isBit (c1 false)
  & join )

(* TODO: Optimize. *)
let goToMark mark : transformer =
  ( goLeftTo (left Ram.input)
  & goRightTo mark )

let removeMarkAndGoLeft mark : transformer =
  ( goToMark mark
  & deleteAndGoLeft mark )

let removeMarkAndGoRight mark : transformer =
  ( goToMark mark
  & deleteAndGoRight mark )

let freshStart : transformer = fun (_, tm) ->
  (fresh "unreachable", tm)

let var_of_value = function
  | Ram.L (Ram.Var v) -> v
  | _ -> failwith "INTERNAL: see desugar_array"

(* NOTE: The "no" branch asks the user to treat explicitly the case when a
nonbit is seen. This happens, for example, when overflowing. *)
(* PRE: Head is on the leftmost (and least significant) bit. *)
let incDec b0 b1 : branch = fun x ->
  let incdec_loop = fresh "incDecLoop" in
  ( changeToState incdec_loop
  & ifEqual b1 & yes_branch ( write b0 & goRight ) & pickNo incdec_loop
  & ifEqual b0 & yes_branch ( write b1 ) )
  x


(* PRE: Head is on the leftmost (and least significant) bit. *)
let increment : transformer =
  ( incDec "b0" "b1"
  & no_branch ( insertOnLeft "b1" )
  & join )

(* PRE: Head is on the leftmost (and least significant) bit. *)
(* NOTE: Caller should handle --0 in no_branch. *)
let decrement : branch =
  ( incDec "b1" "b0"
  (* If you introduced a leading 0, remove it. *)
  & yes_branch
    ( goRight
    & ifIsBit
      & no_branch ( goLeft & deleteBit )
    & join ) )

(* XXX where can be reused? *)
(* WARNING: Cannot be nested, because of repeat_mark. *)
let repeat counter_mark (body : transformer) : transformer = fun x ->
  let loop = fresh "loopRepeat" in
  ( changeToState loop
  & insertOnLeft repeat_mark
  & goToMark counter_mark
  & goRight
  & decrement
  & both_branches ( removeMarkAndGoRight repeat_mark )
  & yes_branch body
  & pickNo loop )
  x

let for_each_symbol symbol end_symbol (body : transformer) : transformer =
  fun x ->
  let loop = fresh "loopHeadForEachSymbol" in
  ( changeToState loop
  & goRight
  & ifEqual symbol
  & yes_branch body
  & pickNo loop
  & ifEqual end_symbol
  & pickYes loop )
  x


let allocate_variables vs : transformer =
  let init v : transformer =
    ( goRight
    & write (left v)
    & goRight
    & write (right v) ) in
  let loop = "loopInputInit" in
  ( write (left Ram.input)
  & changeToState loop
  & goRight
  & ifEqual T.hash_letter
    & no_branch
      ( insertOnLeft (array_left 0)
      & insertOnRight (array_right 0)
      & goRight )
    & yes_branch
      ( write (right Ram.input) )
  & pickYes loop
  & seqs (List.map init vs) )


let markArr mark a vs : transformer =
  let n = List.length vs in
  let index i v =
    let body =
      ( deleteAndGoRight mark
      & goRightTo (array_left (n - i - 1))
      & insertOnRight mark
      & goRight ) in
    ( body & repeat (left v) body ) in
  ( goToMark (left a)
  & insertOnRight mark
  & goRight
   (* on mark *)
  & seqs (list_mapi index vs) )

let markVar mark v : transformer =
  markArr mark v []

let markLvalue mark lvalue : transformer = match lvalue with
  | Ram.Var v -> markVar mark v
  | Ram.Arr (a, vs) -> markArr mark a (List.map var_of_value vs)

let eraseNonmarksAfter mark : transformer = fun x ->
  let loop = fresh "LoopErase" in
  ( goToMark mark
  & goRight
  & changeToState loop
  & maybeDelete (not @< isMark) isMark
  & pickNo loop )
  x

(* WARNING: locally overrides the meaning of {target,source,end)_mark *)
(* NOTE: removes source_mark *)
let copy target_mark source_mark end_mark : transformer = fun x ->
  let copy_loop_head = fresh "copyLoop" in
  ( changeToState copy_loop_head
  & removeMarkAndGoRight source_mark
  & ifEqual end_mark
  & no_branch
    ( saveAndDo
      ( fun saved_letter ->
        ( insertOnRight source_mark
        & goToMark target_mark
        & insertOnLeft saved_letter ) ) )
  & pickYes copy_loop_head )
  x

(* PRE: source_mark should be available for use *)
let copy_var tgt v : transformer =
  ( goToMark (left v)
  & insertOnRight source_mark
  & copy tgt source_mark (right v) )

(* PRE: target is already marked by target_mark *)
let assign_lvalue source =
  let end_mark = match source with
    | Ram.Var w -> right w
    | Ram.Arr _ -> array_right 0 in
  ( markLvalue source_mark source
  & copy target_mark source_mark end_mark )


(* TODO: remove len, so that it agrees with paper *)
let assign_len lvalue : transformer = fun x ->
  let n = match lvalue with | Ram.Var x | Ram.Arr (x, _) -> x in
  let loop = fresh "lenLoop" in
  ( goToMark target_mark
  & insertOnRight "b0"
  & goToMark (left n)
  & insertOnRight source_mark
  & goRight
  & changeToState loop
  & deleteAndGoRight source_mark
  & ifEqual (right n)
  & no_branch
    ( insertOnRight source_mark
    & removeMarkAndGoRight target_mark
    & increment
    & goToMark source_mark )
  & pickYes loop )
  x

let assign_constarr vs w : transformer =
  let n = List.length vs in
  let vs = List.map var_of_value vs in
  let w = var_of_value w in
  let insertDelimiters i =
    ( insertOnRight (array_right i)
    & insertOnRight (array_left i) ) in
  let make i auxI =
    let aux0 = List.hd vs in
    let r = repeat (left aux0) (insertDelimiters (n - i - 1)) in
    if i = 0
    then r
    else
      ( goToMark begin_mark
      & for_each_symbol (array_left (n - i)) end_mark
          ( insertOnRight target_mark
          & eraseNonmarksAfter (left aux0)
          & copy_var (right aux0) auxI
          & removeMarkAndGoLeft target_mark
          & r ) )
  in
  ( goToMark target_mark
  & insertOnLeft begin_mark
  & insertOnRight end_mark
  & deleteAndGoLeft target_mark (* so we can reuse it *)
  & seqs (list_mapi make vs)
  & goToMark begin_mark
  & for_each_symbol (array_left 0) end_mark
    ( insertOnRight target_mark
    & copy_var target_mark w
    & removeMarkAndGoRight target_mark )
  & removeMarkAndGoRight begin_mark
  & removeMarkAndGoRight end_mark
  & insertOnLeft target_mark (* caller expects it *) )

let assign_constnum n : transformer =
  assert (n >= 0);
  let rec bits bs n = if n = 0 then bs else bits (n mod 2 :: bs) (n / 2) in
  let insert = function
    | 0 -> insertOnRight "b0"
    | 1 -> insertOnRight "b1"
    | _ -> failwith "INTERNAL (eijyhgtwgw)" in
  let do_inserts = List.map insert @@ bits [] n in
  ( goToMark target_mark
  & seqs do_inserts )

let assign_constsym s : transformer =
  ( goToMark target_mark
  & insertOnRight s )

(* Replaces [target_mark] by [value]. *)
let assign value : transformer =
  let rm = removeMarkAndGoRight target_mark in
  match value with
  | Ram.L l -> (assign_lvalue l & rm)
  | Ram.R (Ram.Len l) -> (assign_len l & rm)
  | Ram.R (Ram.ConstArr (vs, w)) -> (assign_constarr vs w & rm)
  | Ram.R (Ram.ConstNum n) -> (assign_constnum n & rm)
  | Ram.R (Ram.ConstSym s) -> (assign_constsym s & rm)

let convert_assignment left right : transformer =
  ( markLvalue target_mark left
  & eraseNonmarksAfter target_mark
  & assign right )

let branch_on_cmp v1 rel v2 : branch = fun x ->
  let loopHead = fresh "compareContinue" in
  ( convert_assignment (Ram.Var condition_lhs) v1
  & convert_assignment (Ram.Var condition_rhs) v2
  & goToMark (left condition_lhs)
  & insertOnRight condition_lhs_mark
  & goToMark (left condition_rhs)
  & changeToState loopHead
  & insertOnRight condition_rhs_mark
  & removeMarkAndGoRight condition_lhs_mark
  & saveAndBranch
    ( insertOnRight condition_lhs_mark
    & removeMarkAndGoRight condition_rhs_mark )
    ( fun yes_branch no_branch saved current ->
      if saved = right condition_lhs && current = right condition_rhs
      then yes_branch
      else if saved = current then loopHead
      else no_branch )
  & both_branches (removeMarkAndGoRight condition_lhs_mark)
  & (if rel = Ram.PredNeq then not2 else nop2 ) )
  x


let rec branch_on_and c1 c2 : branch = fun x ->
  let no = fresh "andNo" in
  ( branch_on c1
  & pickYes no
  & branch_on c2
  & no_branch (changeToState no) )
  x

and branch_on_or c1 c2 : branch = fun x ->
  let yes = fresh "orYes" in
  ( branch_on c1
  & pickNo yes
  & branch_on c2
  & yes_branch (changeToState yes) )
  x

and branch_on condition : branch = match condition with
  | Ram.CondAtom (v, p, w) -> branch_on_cmp v p w
  | Ram.CondOp (c1, Ram.OpAnd, c2) -> branch_on_and c1 c2
  | Ram.CondOp (c1, Ram.OpOr, c2) -> branch_on_or c1 c2

let command_if condition (yc : transformer) (nc : transformer) : transformer =
  ( branch_on condition
  & yes_branch yc
  & no_branch nc
  & join )

let command_inc lvalue : transformer =
  ( markLvalue target_mark lvalue
  & removeMarkAndGoRight target_mark
  & increment )

let command_dec lvalue : transformer =
  ( markLvalue target_mark lvalue
  & removeMarkAndGoRight target_mark
  & decrement & pickYes stuck_state )


let rec convert_command state_of_label cmd : transformer =
  let rec_cc = convert_command state_of_label in
  match cmd with
  | Ram.CmdLabel l -> changeToState (state_of_label l)
  | Ram.CmdGoto l -> (changeToState (state_of_label l) & freshStart)
  | Ram.CmdAssignment (l, v) -> convert_assignment l v
  | Ram.CmdIf (b, ys, ns) ->
      let yc = seqs @@ List.map rec_cc ys in
      let nc = seqs @@ List.map rec_cc ns in
      command_if b yc nc
  | Ram.CmdWhile _ | Ram.CmdMatch _ -> failwith "INTERNAL (pvmlthybjs)"
  | Ram.CmdInc l -> command_inc l
  | Ram.CmdDec l -> command_dec l
  | Ram.CmdHalt -> (changeToState T.halt_state & freshStart)

(* TODO: Add optimizations. *)
let tm_of_ram ram =
  let ram = desugar_ram ram in
  fprintf std_formatter "@[AFTER DESUGARING (@\n%a@\n)@\n@]" Ram.pp ram;
  let tm = { T.empty_machine with T.states = [ T.start_state ] } in
  let tm = add_alphabet tm ram in
  let convert_command = convert_command (get_state_of_label ram) in
  let q_stuck, tm = (T.start_state, tm)
    |> allocate_variables ram.Ram.ram_declarations
    |> seqs (List.map convert_command ram.Ram.ram_body)
  in
  let tm = add_states tm in
  tm

let convert fn =
  let ram = Helper.parse_ram fn in
  Ram.check ram;
  let tm = tm_of_ram ram in
  let tmfn = change_suffix ".ram" ".tm" fn in
  let out = open_out tmfn in
  fprintf (formatter_of_out_channel out) "@[%a@]@?" T.pp tm;
  close_out_noerr out

let () =
  let usage = sprintf "usage: %s RAMFILES" Sys.argv.(0) in
  Arg.parse [] convert usage
