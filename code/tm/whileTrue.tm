States { start }
Alphabet { a }
Transitions {
  start hash -> start a Stay // avoids inefficiency in Java translation
  start a -> start a Stay
}
