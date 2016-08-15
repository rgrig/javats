States { start init goA goB checkA checkB rewind }
Alphabet { a b aDone bDone end }
Transitions {
  start hash -> init end Right

  init a -> goA aDone Right
  goA a -> goA a Right
  goA b -> goA b Right
  goA aDone -> checkA aDone Left
  goA bDone -> checkA bDone Left
  goA end -> checkA end Left
  goA hash -> checkA end Left
  checkA a -> rewind aDone Left
  checkA aDone -> Halt
  checkA bDone -> Halt

  init b -> goB bDone Right
  goB b -> goB b Right
  goB a -> goB a Right
  goB bDone -> checkB bDone Left
  goB aDone -> checkB aDone Left
  goB end -> checkB end Left
  goB hash -> checkB end Left
  checkB b -> rewind bDone Left
  checkB aDone -> Halt
  checkB bDone -> Halt

  init aDone -> Halt
  init bDone -> Halt
  init hash -> Halt

  rewind a -> rewind a Left
  rewind b -> rewind b Left
  rewind aDone -> init aDone Right
  rewind bDone -> init bDone Right
}
