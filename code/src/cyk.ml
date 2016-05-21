let nonterminals =
  [ "S", ("A", "X1")
  ; "S", ("A", "D")
  ; "S", ("B", "BC1")
  ; "S", ("B", "C")
  ; "S", ("AB", "CD")
  ; "S", ("C", "CD1")
  ; "S", ("C", "D")
  ; "S", ("A", "AB1")
  ; "S", ("A", "B")
  ; "X", ("A", "X1")
  ; "X", ("A", "D")
  ; "X", ("B", "BC1")
  ; "X", ("B", "C")
  ; "X1", ("X", "D")
  ; "BC", ("B", "BC1")
  ; "BC", ("B", "C")
  ; "BC1", ("BC", "C")
  ; "Y", ("AB", "CD")
  ; "Y", ("C", "CD1")
  ; "Y", ("C", "D")
  ; "Y", ("A", "AB1")
  ; "Y", ("A", "B")
  ; "AB", ("A", "AB1")
  ; "AB", ("A", "B")
  ; "AB1", ("AB", "B")
  ; "CD", ("C", "CD1")
  ; "CD", ("C", "D")
  ; "CD1", ("CD", "D") ]
let terminals =
  [ "A", 'a'
  ; "B", 'b'
  ; "C", 'c'
  ; "D", 'd' ]

let cyk input =
  let n = String.length input in
  let id = Hashtbl.create 1 in
  let get_id = Hashtbl.find id in
  let register_id x =
    if not (Hashtbl.mem id x) then Hashtbl.add id x (Hashtbl.length id) in
  let register_rule (a, (b1, b2)) =
    List.iter register_id [a; b1; b2] in
  List.iter register_rule nonterminals;

  let table =
    Array.init n (fun k ->
    Array.init (n - k) (fun _ ->
    Array.make (Hashtbl.length id) false)) in
  for i = 0 to n - 1 do begin
    let f (nt, t) = if t = input.[i] then table.(0).(i).(get_id nt) <- true in
    List.iter f terminals
  end done;

  for k = 1 to n - 1 do
    for i = 0 to n - k - 1 do
      for j = 1 to k do
        let check_rule (l, (r1, r2)) =
          let l, r1, r2 = get_id l, get_id r1, get_id r2 in
          table.(k).(i).(l) <-
            table.(k).(i).(l) ||
            (table.(j - 1).(i).(r1) && table.(k - j).(i + j).(r2)) in
        List.iter check_rule nonterminals
      done
    done
  done;

  table.(n-1).(0).(get_id "S")
