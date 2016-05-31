open Format
open Std

module Tm = TuringMachine

let allocate_variables entry exit tm =
  todo ()

let tm_of_ram { Ram.ram_declarations; ram_body } =
  let tm = Tm.empty_machine in
  let tm = allocate_variables "start" "exec" tm in
  todo ()

let convert fn =
  let ram = Helper.parse_ram fn in
  Ram.check ram;
  Tm.pp (tm_of_ram ram)

let () =
  let usage = sprintf "usage: %s RAMFILES" Sys.argv.(0) in
  Arg.parse [] convert usage
