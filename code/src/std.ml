open Format

type 'a auto = 'a -> 'a

let ( |> ) x f = f x
let ( <| ) f x = f x

let (@<) f g x = f (g x)
let (@>) f g x = g (f x)

let (>>=) xs f = List.concat (List.map f xs)

let change_suffix old_suffix new_suffix old_filename =
  let stem =
    if Filename.check_suffix old_filename old_suffix then
      Filename.chop_suffix old_filename old_suffix
    else
      old_filename in
  sprintf "%s%s" stem new_suffix

let rec pp_list pp f = function
  | [] -> ()
  | x :: xs -> fprintf f "%a%a" pp x (pp_list pp) xs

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

let rec cartesian = function
  | [] -> [[]]
  | rs :: rss ->
      let rss = cartesian rss in
      let pre r = List.map (fun rs -> r :: rs) rss in
      rs >>= pre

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

let todo () =
  failwith "todo"
