
let () =
  let go f = ignore (Helper.parse f) in
  Arg.parse [] go "usage"

