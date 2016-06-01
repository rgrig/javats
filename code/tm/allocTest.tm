States {
  start wri
  wla wha wra
  wlb whb wrb
  stop
  gotoRightOfA initA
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
  wla hash -> wha leftA Right
  wha hash -> wra hash Right
  wra hash -> wlb rightA Right
  wlb hash -> whb leftB Right
  whb hash -> wrb hash Right
  wrb hash -> gotoRightOfA rightB Left
  gotoRightOfA leftA -> initA leftA Right
//  gotoRightOfA hash -> Halt
  gotoRightOfA _ -> Left
  initA hash -> stop b0 Right
  stop hash -> Halt
}
