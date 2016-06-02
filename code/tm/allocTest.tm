States {
  start wri
  wla wha wra
  wlb whb wrb
  stop
  gra initA
}
Alphabet {
  leftInput rightInput
  leftA rightA
  leftB rightB
  a b0
}
Transitions {
  start hash -> wri leftInput Right
  start _ -> Left
  wri hash -> wla rightInput Right
  wri _ -> Right
  wla hash -> wra leftA Right
  wra hash -> wlb rightA Right
  wlb hash -> wrb leftB Right
  wrb hash -> gra rightB Left
  gra leftA -> initA leftA Right
  gra _ -> Left
  initA rightA -> stop b0;rightA Right
  stop leftB -> Halt
}
