type counter = string
type label = string

type command =
  | Inc of counter * label
  | Dec of counter * label * label

type program = (label * command) list
