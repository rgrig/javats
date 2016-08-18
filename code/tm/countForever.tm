States { start flip rewind }
Alphabet { b0 b1 end }
Transitions {
  start hash -> flip end Right

  flip b1 -> flip b0 Right
  flip b0 -> rewind b1 Left
  flip hash -> rewind b1 Left

  rewind b0 -> rewind b0 Left
  rewind b1 -> rewind b1 Left
  rewind end -> flip end Right
}
