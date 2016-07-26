// Input should be
//  [abcd]*

States {
  start

  countA0 countA1 countA2 countA3 countA4 countA5
  countB0 countB1 countB2 countB3 countB4 countB5
  countC0 countC1 countC2 countC3 countC4 countC5
  countD0 countD1 countD2 countD3 countD4 countD5

  caseA0 caseA1 caseA2 caseA3 caseA4 caseA5 caseA6
    caseA7 caseA8 caseA9 caseA10 caseA11 caseA12 caseA13
  caseB0 caseB1 caseB2 caseB3 caseB4 caseB5 caseB6
    caseB7 caseB8 caseB9 caseB10 caseB11 caseB12 caseB13
    caseB14

  reset0 reset1 reset2
}
Alphabet {
  a b c d b0 b1
  am bm cm dm b0m b1m
  dInput dCountA dCountB dCountC dCountD dEnd
}
Transitions {
  start hash -> countA0 dInput Right

  // Count A
  countA0 hash -> countA1 dCountA Right
  countA0 _ -> Right

  countA1 hash -> countA2 b0 Left

  countA2 dInput -> countA3 dInput Right // find an A
  countA2 _ -> Left

  countA3 a -> countA4 am Right
  countA3 dCountA -> countB0 dCountA Right
  countA3 _ -> Right

  countA4 dCountA -> countA5 dCountA Right
  countA4 _ -> Right

  countA5 b1 -> countA5 b0 Right  // increment counter
  countA5 b0 -> countA2 b1 Left
  countA5 hash -> countA2 b1 Left


  // Count B
  countB0 hash -> countB1 dCountB Right
  countB0 _ -> Right

  countB1 hash -> countB2 b0 Left

  countB2 dInput -> countB3 dInput Right // find an B
  countB2 _ -> Left

  countB3 b -> countB4 bm Right
  countB3 dCountB -> countC0 dCountB Right
  countB3 _ -> Right

  countB4 dCountB -> countB5 dCountB Right
  countB4 _ -> Right

  countB5 b1 -> countB5 b0 Right  // increment counter
  countB5 b0 -> countB2 b1 Left
  countB5 hash -> countB2 b1 Left


  // Count C
  countC0 hash -> countC1 dCountC Right
  countC0 _ -> Right

  countC1 hash -> countC2 b0 Left

  countC2 dInput -> countC3 dInput Right // find an C
  countC2 _ -> Left

  countC3 c -> countC4 cm Right
  countC3 dCountC -> countD0 dCountC Right
  countC3 _ -> Right

  countC4 dCountC -> countC5 dCountC Right
  countC4 _ -> Right

  countC5 b1 -> countC5 b0 Right  // increment counter
  countC5 b0 -> countC2 b1 Left
  countC5 hash -> countC2 b1 Left


  // Count D
  countD0 hash -> countD1 dCountD Right
  countD0 _ -> Right

  countD1 hash -> countD2 b0 Left

  countD2 dInput -> countD3 dInput Right // find an D
  countD2 _ -> Left

  countD3 d -> countD4 dm Right
  countD3 dCountD -> caseA0 dCountD Left
  countD3 _ -> Right

  countD4 dCountD -> countD5 dCountD Right
  countD4 _ -> Right

  countD5 b1 -> countD5 b0 Right  // increment counter
  countD5 b0 -> countD2 b1 Left
  countD5 hash -> countD2 b1 Left


  // Case A: count(A)=count(B) and count(C)=count(D)
  caseA0 dCountA -> caseA1 dCountA Right
  caseA0 _ -> Left

  caseA1 b0 -> caseA2 b0m Right
  caseA1 b1 -> caseA3 b1m Right
  caseA1 dCountB -> caseA4 dCountB Right
  caseA1 _ -> Right

  caseA2 dCountB -> caseA5 dCountB Right
  caseA2 _ -> Right

  caseA3 dCountB -> caseA6 dCountB Right
  caseA3 _ -> Right

  caseA4 b0m -> caseA4 b0m Right
  caseA4 b1m -> caseA4 b1m Right
  caseA4 dCountC -> caseA7 dCountC Right
  caseA4 _ -> reset0

  caseA5 b0m -> caseA5 b0m Right
  caseA5 b1m -> caseA5 b1m Right
  caseA5 b0 -> caseA0 b0m Left
  caseA5 _ -> reset0

  caseA6 b0m -> caseA6 b0m Right
  caseA6 b1m -> caseA6 b1m Right
  caseA6 b1 -> caseA0 b1m Left
  caseA6 _ -> reset0

  caseA7 dCountC -> caseA8 dCountC Right
  caseA7 _ -> Left

  caseA8 b0 -> caseA9 b0m Right
  caseA8 b1 -> caseA10 b1m Right
  caseA8 dCountD -> caseA11 dCountD Right
  caseA8 _ -> Right // skip b0m b1m

  caseA9 dCountD -> caseA12 dCountD Right
  caseA9 _ -> Right

  caseA10 dCountD -> caseA13 dCountD Right
  caseA10 _ -> Right

  caseA11 b0m -> caseA11 b0m Right
  caseA11 b1m -> caseA11 b1m Right
  caseA11 hash -> Halt
  caseA11 _ -> reset0

  caseA12 b0m -> caseA12 b0m Right
  caseA12 b1m -> caseA12 b1m Right
  caseA12 b0 -> caseA7 b0m Left
  caseA12 _ -> reset0

  caseA13 b0m -> caseA13 b0m Right
  caseA13 b1m -> caseA13 b1m Right
  caseA13 b1 -> caseA7 b1m Left
  caseA13 _ -> reset0

  // Reset marks on counters, in preparation for Case B
  reset0 dInput -> reset1 dInput Right
  reset0 _ -> Left

  reset1 dCountA -> reset2 dCountA Right
  reset1 _ -> Right

  reset2 b0m -> reset2 b0 Right
  reset2 b1m -> reset2 b1 Right
  reset2 hash -> caseB0 dEnd Left
  reset2 _ -> Right


  // Case B: count(A)=count(D) and count(B)=count(C)
  caseB0 dCountA -> caseB1 dCountA Right
  caseB0 _ -> Left

  caseB1 b0 -> caseB2 b0m Right
  caseB1 b1 -> caseB3 b1m Right
  caseB1 dCountB -> caseB4 dCountB Right
  caseB1 _ -> Right

  caseB2 dCountD -> caseB5 dCountD Right
  caseB2 _ -> Right

  caseB3 dCountD -> caseB6 dCountD Right
  caseB3 _ -> Right

  caseB4 dCountD -> caseB14 dCountD Right
  caseB4 _ -> Right

  caseB14 b0m -> caseB14 b0m Right
  caseB14 b1m -> caseB14 b1m Right
  caseB14 dEnd -> caseB7 dEnd Left

  caseB5 b0m -> caseB5 b0m Right
  caseB5 b1m -> caseB5 b1m Right
  caseB5 b0 -> caseB0 b0m Left

  caseB6 b0m -> caseB6 b0m Right
  caseB6 b1m -> caseB6 b1m Right
  caseB6 b1 -> caseB0 b1m Left

  caseB7 dCountB -> caseB8 dCountB Right
  caseB7 _ -> Left

  caseB8 b0 -> caseB9 b0m Right
  caseB8 b1 -> caseB10 b1m Right
  caseB8 dCountC -> caseB11 dCountC Right
  caseB8 _ -> Right // skip b0m b1m

  caseB9 dCountC -> caseB12 dCountC Right
  caseB9 _ -> Right

  caseB10 dCountC -> caseB13 dCountC Right
  caseB10 _ -> Right

  caseB11 b0m -> caseB11 b0m Right
  caseB11 b1m -> caseB11 b1m Right
  caseB11 dCountD -> Halt

  caseB12 b0m -> caseB12 b0m Right
  caseB12 b1m -> caseB12 b1m Right
  caseB12 b0 -> caseB7 b0m Left

  caseB13 b0m -> caseB13 b0m Right
  caseB13 b1m -> caseB13 b1m Right
  caseB13 b1 -> caseB7 b1m Left
}
