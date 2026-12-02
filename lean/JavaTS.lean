import JavaTS.Main
import JavaTS.Legal

/-!
A formalization of Theorem 1 of "Java Generics Are Turing Complete".

What one has to read to trust the result:

* `JavaTS.Subtyping`: types, class tables, `⊑`, `<:` (§3 of the paper);
* `JavaTS.Turing`: Turing machines (§3);
* `JavaTS.Reduction`: the class table of Fig. 4 and the subtyping query (§5);
* `JavaTS.main`: the Turing machine halts if and only if the query holds;
* `JavaTS.table_valid`, `JavaTS.table_wellFormed`, `JavaTS.table_noMultipleInstantiation`:
  the class table is one that Java accepts.

The rest is proof: `Basic` (derivation heights), `Table` (the relation `⊑*` of Fig. 4),
`Simulation` (steps of the subtyping machine), `Tape` (the invariant).
-/
