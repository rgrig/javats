states { flip rewind }
alphabet { b0 b1 end }
transitions {
  start end -> flip end right
  flip b0 -> rewind b1 left
  flip b1 -> flip b0 right
  flip end -> halt
  rewind b0 -> rewind b0 left
  rewind b1 -> rewind b1 left
  rewind end -> flip end right
}
