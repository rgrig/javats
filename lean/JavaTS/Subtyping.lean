/-
The fragment of Java's type system from §3 of the paper (after Kennedy and Pierce):
generic classes, all of whose type parameters are contravariant.
-/
namespace JavaTS

/-- A type is a type variable or a class applied to type arguments (`C t₁ … tₘ`).
Variables are numbered: `var i` plays the role of the paper's `xᵢ₊₁`. -/
inductive Ty (C : Type) where
  | var (x : Nat)
  | app (c : C) (args : List (Ty C))

namespace Ty
variable {C : Type}

/-- `t.subst ts` replaces each variable `var i` in `t` by `ts[i]`. -/
def subst (ts : List (Ty C)) : Ty C → Ty C
  | var x => ts.getD x (var x)
  | app c args => app c (args.map (subst ts))

/-- `IsType arity m t`: every class in `t` is applied to as many arguments as its arity,
and the variables of `t` are among `var 0, …, var (m-1)`. -/
inductive IsType (arity : C → Nat) (m : Nat) : Ty C → Prop
  | var {x : Nat} : x < m → IsType arity m (var x)
  | app {c : C} {args : List (Ty C)} :
      args.length = arity c → (∀ t ∈ args, IsType arity m t) → IsType arity m (app c args)

/-- `Polar neg t`: when `t` stands in a position of polarity `neg` (negative if `true`),
all variables of `t` occur negatively. Each argument position flips the polarity,
because all parameters are contravariant. -/
inductive Polar : Bool → Ty C → Prop
  | var {x : Nat} : Polar true (var x)
  | app {neg : Bool} {c : C} {args : List (Ty C)} :
      (∀ t ∈ args, Polar (!neg) t) → Polar neg (app c args)

end Ty

/-- The inheritance rule `C x₁ … xₘ ⊑ D t₁ … tₙ`, where `C = sub`, `m` is the arity of `C`,
`D = sup`, and `[t₁, …, tₙ] = args`. -/
structure Rule (C : Type) where
  sub : C
  sup : C
  args : List (Ty C)

/-- A class table: arities and a finite set of inheritance rules. -/
structure ClassTable (C : Type) where
  arity : C → Nat
  rules : List (Rule C)

/-- Reflexive transitive closure. -/
inductive Star {α : Type} (R : α → α → Prop) (a : α) : α → Prop
  | refl : Star R a a
  | tail {b c : α} : Star R a b → R b c → Star R a c

namespace ClassTable
variable {C : Type} (ct : ClassTable C)

/-- The side conditions on inheritance rules: in `C x₁ … xₘ ⊑ D t₁ … tₙ`, the right-hand side
is a type over the variables `x₁, …, xₘ`. -/
def Valid : Prop :=
  ∀ r ∈ ct.rules, Ty.IsType ct.arity (ct.arity r.sub) (.app r.sup r.args)

/-- The relation `⊑` between types: the instances `t_L σ ⊑ t_R σ` of inheritance rules. -/
inductive Inh : Ty C → Ty C → Prop
  | intro {r : Rule C} {ts : List (Ty C)} :
      r ∈ ct.rules → ts.length = ct.arity r.sub →
      Inh (.app r.sub ts) (.app r.sup (r.args.map (Ty.subst ts)))

/-- The subtyping relation `<:`, given by rule (1) of the paper:
from `A t̄ ⊑* C t̄'` and `t''ᵢ <: t'ᵢ` for all `i`, conclude `A t̄ <: C t̄''`. -/
inductive Sub : Ty C → Ty C → Prop
  | rule {a c : C} {ts ts' ts'' : List (Ty C)} :
      Star ct.Inh (.app a ts) (.app c ts') →
      ts''.length = ts'.length →
      (∀ p ∈ ts''.zip ts', Sub p.1 p.2) →
      Sub (.app a ts) (.app c ts'')

/-- Kennedy and Pierce's well-formedness condition, specialised to contravariant parameters:
type variables occur only negatively in the right-hand sides of inheritance rules.
For a rule `C x ⊑ D₁ … Dₙ x` this says that `n` is odd. -/
def WellFormed : Prop :=
  ∀ r ∈ ct.rules, Ty.Polar false (.app r.sup r.args)

/-- Java forbids multiple instantiation inheritance:
no type has two different instantiations of the same class among its supertypes. -/
def NoMultipleInstantiation : Prop :=
  ∀ (t : Ty C) (c : C) (as as' : List (Ty C)),
    Star ct.Inh t (.app c as) → Star ct.Inh t (.app c as') → as = as'

end ClassTable

end JavaTS
