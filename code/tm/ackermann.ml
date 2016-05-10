module S = Syntax

let program =
  [ S.proc ["x"] "succ" ["x"] []
    [ S.inc "x"; S.ret ]
  ; S.proc ["x"] "pred" ["x"] []
    [ S.dec "x"; S.ret ]
  ; S.proc ["r"] "ack" ["m"; "n"]
    ["mp"; "np"; "a"] (* locals *)
    [ S.ct "zero" 0
    ; S.ct "one" 1
    ; S.ifeq "m" "zero"
      [ S.call ["r"] "succ" ["n"]; S.ret ]
    ; S.call ["mp"] "pred" ["m"]
    ; S.ifeq "n" "zero"
      [ S.call ["r"] "ack" ["mp"; "one"]; S.ret ]
    ; S.call ["np"] "pred" ["n"]
    ; S.call ["a"] "ack" ["m"; "np"]
    ; S.call ["r"] "ack" ["mp"; "a"]
    ; S.ret ]
  ; S.proc [] "main" [] ["a"; "zero"; "one"; "two"; "ten"]
    [ S.ct "ten" 10
    ; S.ct "two" 2
    ; S.ct "one" 1
    ; S.ct "zero" 0
    ; S.call ["a"] "ack" ["one"; "zero"]
    ; S.ifgt "a" "one" [ S.halt ]
    ; S.call [] "main" [] ] ]
