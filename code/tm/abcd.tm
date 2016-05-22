// Input should be
//  delimit [abcd]* hash

States {
  countAinit0 countAinit1 countAfind countAgoright countAinc
  countBinit0 countBinit1 countBfind countBgoright countBinc
  countCinit0 countCinit1 countCfind countCgoright countCinc
  countDinit0 countDinit1 countDfind countDgoright countDinc

  caseAmBmCnDnAisBgoIA
  caseAmBmCnDnAisBmarkA
  caseAmBmCnDnAisBcheckB0
  caseAmBmCnDnAisBcheckB1
  caseAmBmCnDnAisBcheckBdone
}
Alphabet {
  a b c d b0 b1
  am bm cm dm b0m b1m
  delimit
}
Transitions {
  countAinit0 hash -> countAinit1 delimit Right
  countAinit0 _ -> Right
  countAinit1 hash -> countAfind b0 Left
  countAfind a -> countAgoright am Right
  countAfind delimit -> countBinit0 delimit Right
  countAfind _ -> Left
  countAgoright delimit -> countAinc delimit Right
  countAgoright _ -> Right
  countAinc b1 -> countAinc b0 Right
  countAinc b0 -> countAfind b1 Left
  countAinc hash -> countAfind b1 Left

  countBinit0 hash -> countBinit1 delimit Right
  countBinit0 _ -> Right
  countBinit1 hash -> countBfind b0 Left
  countBfind a -> countBgoright am Right
  countBfind delimit -> countCinit0 delimit Right
  countBfind _ -> Left
  countBgoright delimit -> countBinc delimit Right
  countBgoright _ -> Right
  countBinc b1 -> countBinc b0 Right
  countBinc b0 -> countBfind b1 Left
  countBinc hash -> countBfind b1 Left

  countCinit0 hash -> countCinit1 delimit Right
  countCinit0 _ -> Right
  countCinit1 hash -> countCfind b0 Left
  countCfind a -> countCgoright am Right
  countCfind delimit -> countDinit0 delimit Right
  countCfind _ -> Left
  countCgoright delimit -> countCinc delimit Right
  countCgoright _ -> Right
  countCinc b1 -> countCinc b0 Right
  countCinc b0 -> countCfind b1 Left
  countCinc hash -> countCfind b1 Left

  countDinit0 hash -> countDinit1 delimit Right
  countDinit0 _ -> Right
  countDinit1 hash -> countDfind b0 Left
  countDfind a -> countDgoright am Right
  countDfind delimit -> caseAmBmCnDnAisBgoIA delimit Right
  countDfind _ -> Left
  countDgoright delimit -> countDinc delimit Right
  countDgoright _ -> Right
  countDinc b1 -> countDinc b0 Right
  countDinc b0 -> countDfind b1 Left
  countDinc hash -> countDfind b1 Left

  caseAmBmCnDnAisBgoIA delimit -> caseAmBmCnDnAisBmarkA delimit Right
  caseAmBmCnDnAisBgoIA _ -> Right
  caseAmBmCnDnAisBmarkA b0 -> caseAmBmCnDnAisBcheckB0 b0m Right
  caseAmBmCnDnAisBmarkA b1 -> caseAmBmCnDnAisBcheckB1 b1m Right
  caseAmBmCnDnAisBmarkA delimit -> caseAmBmCnDnAisBcheckBdone delimit Right
  // CONTINUE HERE
}
