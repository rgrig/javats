import JavaTS.Subtyping

/-
Class tables in which all classes have arity 1, apart from one class of arity 0.
Both reductions produce such class tables.
-/
namespace JavaTS

variable {C : Type}

/-- `wd [C₁, …, Cₙ] t` is the type `C₁ (C₂ (… (Cₙ t)))`. -/
def wd (w : List C) (t : Ty C) : Ty C :=
  w.foldr (fun c t => .app c [t]) t

/-- The class table that has the rule `c x ⊑ d t` whenever `f c d = some t`,
for `c` and `d` among `classes`. It has at most one rule for each pair of classes. -/
def ClassTable.ofFun (arity : C → Nat) (classes : List C) (f : C → C → Option (Ty C)) :
    ClassTable C where
  arity := arity
  rules := classes.flatMap fun c => classes.filterMap fun d =>
    (f c d).map fun t => ⟨c, d, [t]⟩

end JavaTS
