States { start flip rewind }
Alphabet { b0 b1 end }
Transitions {
  start hash -> flip end Right
  flip b0 -> rewind b1 Left
  flip b1 -> flip b0 Right
  flip hash -> Halt
  rewind b0 -> rewind b0 Left
  rewind b1 -> rewind b1 Left
  rewind end -> flip end Right
}
