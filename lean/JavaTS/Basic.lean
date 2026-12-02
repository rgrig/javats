import JavaTS.Subtyping

/-
Generic facts about `Star` and `Sub`, valid for every class table.
-/
namespace JavaTS

namespace Star
variable {α : Type} {R : α → α → Prop} {a b c : α}

theorem single (h : R a b) : Star R a b := .tail .refl h

theorem trans (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

end Star

namespace ClassTable
variable {C : Type}

/-- `SubN ct n t t'`: there is a derivation of `t <: t'` of height at most `n`.
The simulation argument measures progress by how much of a derivation is left. -/
inductive SubN (ct : ClassTable C) : Nat → Ty C → Ty C → Prop
  | rule {n : Nat} {a c : C} {ts ts' ts'' : List (Ty C)} :
      Star ct.Inh (.app a ts) (.app c ts') →
      ts''.length = ts'.length →
      (∀ p ∈ ts''.zip ts', SubN ct n p.1 p.2) →
      SubN ct (n + 1) (.app a ts) (.app c ts'')

variable {ct : ClassTable C} {n m : Nat} {t t' : Ty C}

theorem SubN.succ (h : SubN ct n t t') : SubN ct (n + 1) t t' := by
  induction h with
  | rule hs hl _ ih => exact .rule hs hl ih

theorem SubN.mono (h : SubN ct n t t') (hle : n ≤ m) : SubN ct m t t' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem SubN.sub (h : SubN ct n t t') : ct.Sub t t' := by
  induction h with
  | rule hs hl _ ih => exact .rule hs hl ih

private theorem exists_common {α : Type} {P : Nat → α → Prop}
    (mono : ∀ n m a, n ≤ m → P n a → P m a) :
    ∀ l : List α, (∀ a ∈ l, ∃ n, P n a) → ∃ n, ∀ a ∈ l, P n a
  | [], _ => ⟨0, nofun⟩
  | a :: l, h => by
    obtain ⟨n, hn⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := exists_common mono l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max n m, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact mono _ _ _ (Nat.le_max_left ..) hn
    · exact mono _ _ _ (Nat.le_max_right ..) (hm b hb)

theorem Sub.subN (h : ct.Sub t t') : ∃ n, SubN ct n t t' := by
  induction h with
  | rule hs hl _ ih =>
    obtain ⟨n, hn⟩ := exists_common (P := fun n (p : Ty C × Ty C) => SubN ct n p.1 p.2)
      (fun _ _ _ hle h => SubN.mono h hle) _ ih
    exact ⟨n + 1, .rule hs hl hn⟩

theorem star_var {x : Nat} {u : Ty C} (h : Star ct.Inh (.var x) u) : u = .var x := by
  induction h with
  | refl => rfl
  | tail _ h ih => subst ih; cases h

theorem not_subN_zero : ¬ SubN ct 0 t t' := nofun

/-- When all classes involved are unary and `A t` has exactly one instantiation `C u` of `C`
among its supertypes, rule (1) has exactly one use: `A t <: C t''` reduces to `t'' <: u`. -/
theorem subN_unary {a c : C} {t t'' u : Ty C}
    (h : ∀ t', Star ct.Inh (.app a [t]) (.app c [t']) ↔ t' = u) :
    SubN ct (n + 1) (.app a [t]) (.app c [t'']) ↔ SubN ct n t'' u := by
  constructor
  · intro hs
    cases hs with
    | @rule _ _ _ _ ts' _ hs hl hp =>
      obtain ⟨t', rfl⟩ := List.length_eq_one_iff.1 hl.symm
      obtain rfl := (h t').1 hs
      exact hp (t'', t') (by simp)
  · intro hs
    exact .rule ((h u).2 rfl) rfl (by simpa using hs)

end ClassTable

end JavaTS
