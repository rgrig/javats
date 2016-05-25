open Format
open Std

let interpret fn =
  let ram = Helper.parse_ram fn in
  ()

let () =
  if Array.length Sys.argv <> 2 then
    printf "@[usage: echo \"TAPE\" | %s RAM@." Sys.argv.(0)
  else
    interpret Sys.argv.(1)

