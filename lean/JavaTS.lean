import JavaTS.Sweep.Main
import JavaTS.Sweep.Legal
import JavaTS.Direct.Main
import JavaTS.Direct.Legal

/-!
A formalization of Theorem 1 of "Java Generics Are Turing Complete", twice:

* `JavaTS.Sweep` follows §5 of the paper: the head of the subtyping machine sweeps
  back and forth over the whole tape;
* `JavaTS.Direct` uses a class table in which the head turns around wherever it needs to
  (described in `direct.tex`).

What one has to read to trust the results:

* `JavaTS.Subtyping`: types, class tables, `⊑`, `<:` (§3 of the paper);
* `JavaTS.Turing`: Turing machines (§3);
* `JavaTS.Unary`: unary types as words, class tables given by a function;
* `JavaTS.Sweep.Reduction`, `JavaTS.Direct.Reduction`: the class tables and the queries;
* `main` in both namespaces: the Turing machine halts if and only if the query holds;
* `table_valid`, `table_wellFormed`, `table_noMultipleInstantiation` in both namespaces:
  the class table is one that Java accepts.

The rest is proof. Shared: `Basic` (derivation heights), `Machine` (steps of subtyping
machines), `OfFun` (unary class tables). Per reduction: `Table` (the relation `⊑*`) and,
for `Sweep`, `Simulation` and `Tape` (moves of the head, the invariant).
-/
