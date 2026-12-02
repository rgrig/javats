import JavaTS.Basic
import JavaTS.Unary
import JavaTS.Turing

/-
Subtyping machines (§4 of the paper), in the form used by the proofs.

A subtyping query between unary types has at most one derivation, a chain.
So we follow the chain: `LeadsLt p q` says that deriving `p` amounts to deriving `q`,
which is strictly lower in the chain.
-/
namespace JavaTS

theorem Dir.flip_flip (d : Dir) : d.flip.flip = d := by cases d <;> rfl

section wd
variable {C : Type}

@[simp] theorem wd_nil (t : Ty C) : wd [] t = t := rfl

@[simp] theorem wd_cons (c : C) (w : List C) (t : Ty C) : wd (c :: w) t = .app c [wd w t] := rfl

theorem wd_append (w w' : List C) (t : Ty C) : wd (w ++ w') t = wd w (wd w' t) := by
  induction w <;> simp [*]

@[simp] theorem subst_app_one (σ : List (Ty C)) (c : C) (t : Ty C) :
    (Ty.app c [t]).subst σ = .app c [t.subst σ] := by
  simp [Ty.subst]

@[simp] theorem subst_wd (σ : List (Ty C)) (w : List C) (t : Ty C) :
    (wd w t).subst σ = wd w (t.subst σ) := by
  induction w <;> simp [*]

@[simp] theorem subst_var_zero (t : Ty C) : (Ty.var 0).subst [t] = t := by
  simp [Ty.subst]

@[simp] theorem subst_closed (σ : List (Ty C)) (c : C) : (Ty.app c []).subst σ = .app c [] := by
  simp [Ty.subst]

end wd

/-- `(u, v)` stands for the query `u z <: v z`, where `z` is the class of arity 0. -/
abbrev Query (C : Type) := List C × List C

namespace ClassTable
variable {C : Type} (ct : ClassTable C) (z : Ty C)

def Holds (p : Query C) : Prop := ct.Sub (wd p.1 z) (wd p.2 z)

def HoldsN (n : Nat) (p : Query C) : Prop := ct.SubN n (wd p.1 z) (wd p.2 z)

/-- `q` implies `p`, and a derivation of `p` contains a derivation of `q`. -/
structure Leads (p q : Query C) : Prop where
  back : ct.Holds z q → ct.Holds z p
  fwd : ∀ n, ct.HoldsN z n p → ∃ m, m ≤ n ∧ ct.HoldsN z m q

/-- As `Leads`, but the derivation of `q` is strictly smaller. -/
structure LeadsLt (p q : Query C) : Prop where
  back : ct.Holds z q → ct.Holds z p
  fwd : ∀ n, ct.HoldsN z n p → ∃ m, m < n ∧ ct.HoldsN z m q

variable {ct z} {p q r : Query C}

theorem Leads.refl (p : Query C) : ct.Leads z p p :=
  ⟨id, fun n h => ⟨n, Nat.le_refl n, h⟩⟩

theorem Leads.trans (h₁ : ct.Leads z p q) (h₂ : ct.Leads z q r) : ct.Leads z p r :=
  ⟨h₁.back ∘ h₂.back, fun n h =>
    let ⟨m, hm, h⟩ := h₁.fwd n h
    let ⟨k, hk, h⟩ := h₂.fwd m h
    ⟨k, Nat.le_trans hk hm, h⟩⟩

theorem LeadsLt.trans_leads (h₁ : ct.LeadsLt z p q) (h₂ : ct.Leads z q r) : ct.LeadsLt z p r :=
  ⟨h₁.back ∘ h₂.back, fun n h =>
    let ⟨m, hm, h⟩ := h₁.fwd n h
    let ⟨k, hk, h⟩ := h₂.fwd m h
    ⟨k, Nat.lt_of_le_of_lt hk hm, h⟩⟩

theorem LeadsLt.leads (h : ct.LeadsLt z p q) : ct.Leads z p q :=
  ⟨h.back, fun n hn => let ⟨m, hm, h⟩ := h.fwd n hn; ⟨m, Nat.le_of_lt hm, h⟩⟩

theorem LeadsLt.trans (h₁ : ct.LeadsLt z p q) (h₂ : ct.LeadsLt z q r) : ct.LeadsLt z p r :=
  h₁.trans_leads h₂.leads

/-- One step of the subtyping machine:
if `c x ⊑* e t` only for `t = w x`, then `c u <: e v` amounts to `v <: w u`. -/
theorem step {c e : C} {w : List C}
    (h : ∀ t t', Star ct.Inh (.app c [t]) (.app e [t']) ↔ t' = wd w t) (u v : List C) :
    ct.LeadsLt z (c :: u, e :: v) (v, w ++ u) := by
  have key : ∀ n, ct.HoldsN z (n + 1) (c :: u, e :: v) ↔ ct.HoldsN z n (v, w ++ u) := fun n => by
    simp only [HoldsN, wd_cons, wd_append]
    exact subN_unary fun t' => h _ t'
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := Sub.subN hq
    exact ((key n).2 hn).sub
  · intro n hn
    cases n with
    | zero => exact absurd hn not_subN_zero
    | succ n => exact ⟨n, Nat.lt_succ_self n, (key n).1 hn⟩

section Simulation
variable {Q Γ : Type} [DecidableEq Q] {tm : TM Q Γ} {Inv : Cfg Q Γ → Query C → Prop}
  (hhalt : ∀ c q, Inv c q → c.state = tm.halt → ct.Holds z q)
  (hsim : ∀ c q, Inv c q → c.state ≠ tm.halt → ∃ q', Inv (tm.step c) q' ∧ ct.LeadsLt z q q')
include hhalt hsim

private theorem holds_of_halts {c : Cfg Q Γ} {q : Query C} (hq : Inv c q) {n : Nat}
    (h : (tm.run n c).state = tm.halt) : ct.Holds z q := by
  induction n generalizing c q with
  | zero => exact hhalt c q hq h
  | succ n ih =>
    by_cases hs : c.state = tm.halt
    · exact hhalt c q hq hs
    · obtain ⟨q', hq', hl⟩ := hsim c q hq hs
      exact hl.back (ih hq' h)

omit hhalt in
private theorem halts_of_holdsN (n : Nat) {c : Cfg Q Γ} {q : Query C} (hq : Inv c q)
    (h : ct.HoldsN z n q) : ∃ k, (tm.run k c).state = tm.halt := by
  by_cases hs : c.state = tm.halt
  · exact ⟨0, hs⟩
  · obtain ⟨q', hq', hl⟩ := hsim c q hq hs
    obtain ⟨m, hm, h'⟩ := hl.fwd n h
    obtain ⟨k, hk⟩ := halts_of_holdsN m hq' h'
    exact ⟨k + 1, hk⟩
termination_by n

/-- Suppose that the queries related to the configurations of a Turing machine by `Inv` hold
in the halt state, and otherwise lead to the queries related to the next configuration.
Then such a query holds if and only if the Turing machine halts. -/
theorem halts_iff_holds {c : Cfg Q Γ} {q : Query C} (hq : Inv c q) :
    (∃ n, (tm.run n c).state = tm.halt) ↔ ct.Holds z q :=
  ⟨fun ⟨_, hn⟩ => holds_of_halts hhalt hsim hq hn,
    fun h => let ⟨n, hn⟩ := Sub.subN h; halts_of_holdsN hsim n hq hn⟩

end Simulation

end ClassTable

end JavaTS
