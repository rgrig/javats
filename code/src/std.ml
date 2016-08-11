open Format

let ( |> ) x f = f x
let ( <| ) f x = f x

let (@<) f g x = f (g x)
let (@>) f g x = g (f x)

let change_suffix old_suffix new_suffix old_filename =
  let stem =
    if Filename.check_suffix old_filename old_suffix then
      Filename.chop_suffix old_filename old_suffix
    else
      old_filename in
  sprintf "%s%s" stem new_suffix

let rec pp_list pp f = function
  | [] -> ()
  | x :: xs -> pp f x; pp_list pp f xs

let pp_list_sep sep pp f =
  let ppp f x = fprintf f "%s%a" sep pp x in
  function
  | [] -> ()
  | [x] -> fprintf f "%a" pp x
  | x :: xs -> fprintf f "%a%a" pp x (pp_list ppp) xs

let pp_string f x =
  fprintf f "%s" x

let pp_int f x =
  fprintf f "%d" x

let fresh =
  let n = ref (-1) in
  fun pre -> incr n; sprintf "%s%d" pre !n

let c1 r _ = r
let c2 r _ _ = r

(* TODO: switch to String.equal, after >= 4.03.1; or just do it fast without sub *)
let starts_with s t =
  try s = (String.sub t 0 (String.length s))
  with Invalid_argument _ -> false

module StringMap = Map.Make (String)
module StringSet = Set.Make (String)

let uniq xs =
  let rec f xs y = function
    | [] -> y :: xs
    | z :: zs -> if z = y then f xs y zs else f (y :: xs) z zs in
  match List.sort compare xs with
  | [] -> []
  | x :: xs -> f [] x xs

let list_mapi f xs =
  let g (n, ys) x = (n + 1, f n x :: ys) in
  List.rev (snd (List.fold_left g (0, []) xs))

(* tail recursive *)
let list_map f xs =
  List.rev @@ List.rev_map f xs

let flip f x y =
  f y x

(* tail recursive *)
let list_foldr f xs x =
  List.fold_left (flip f) x (List.rev xs)

let list_concat xss =
  let f ys xs = List.rev_append xs ys in
  List.rev @@ List.fold_left f [] xss

let (>>=) xs f =
  list_concat (list_map f xs)

let rec cartesian = function
  | [] -> [[]]
  | rs :: rss ->
      let rss = cartesian rss in
      let pre r = list_map (fun rs -> r :: rs) rss in
      rs >>= pre

let todo () =
  failwith "todo"
