States { start init go0 go1 check0 check1 rewind }
Alphabet { b0 b1 b0done b1done end }
Transitions {
  start hash -> init end Right

  init b0 -> go0 b0done Right
  go0 b0 -> go0 b0 Right
  go0 b1 -> go0 b1 Right
  go0 b0done -> check0 b0done Left
  go0 b1done -> check0 b1done Left
  go0 end -> check0 end Left
  go0 hash -> check0 end Left
  check0 b0 -> rewind b0done Left
  check0 b0done -> Halt
  check0 b1done -> Halt

  init b1 -> go1 b1done Right
  go1 b1 -> go1 b1 Right
  go1 b0 -> go1 b0 Right
  go1 b1done -> check1 b1done Left
  go1 b0done -> check1 b0done Left
  go1 end -> check1 end Left
  go1 hash -> check1 end Left
  check1 b1 -> rewind b1done Left
  check1 b0done -> Halt
  check1 b1done -> Halt

  init b0done -> Halt
  init b1done -> Halt
  init hash -> Halt

  rewind b0 -> rewind b0 Left
  rewind b1 -> rewind b1 Left
  rewind b0done -> init b0done Right
  rewind b1done -> init b1done Right
}
