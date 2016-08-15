MAINS="run_simper run_tm cyk_of_cfg tm_of_simper java_of_tm"
TYPE="native"

eval $(opam config env)
mkdir -p bin
for f in $MAINS; do
  ocamlbuild $f.$TYPE
  cp $(readlink -e $f.$TYPE) bin/$f
done
