import JavaTS.Machine

/-
Facts about the class tables `ClassTable.ofFun`, as used by both reductions:
all classes but one are unary, and rules have the form `c x ⊑ d w x` or `c x ⊑ d w z`.
-/
namespace JavaTS

namespace ClassTable
variable {C : Type} {arity : C → Nat} {classes : List C} {f : C → C → Option (Ty C)} {z : C}

theorem mem_rules_ofFun {r : Rule C} :
    r ∈ (ofFun arity classes f).rules ↔
      ∃ c d t, (c ∈ classes ∧ d ∈ classes) ∧ f c d = some t ∧ r = ⟨c, d, [t]⟩ := by
  simp only [ofFun, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, d, hd, t, h, rfl⟩
    exact ⟨c, d, t, ⟨hc, hd⟩, h, rfl⟩
  · rintro ⟨c, d, t, ⟨hc, hd⟩, h, rfl⟩
    exact ⟨c, hc, d, hd, t, h, rfl⟩

/-- `z` has arity 0, the other classes have arity 1, and every rule is
`c x ⊑ d w x` with `w` of even length, or `c x ⊑ d w z`. -/
structure IsUnary (arity : C → Nat) (z : C) (f : C → C → Option (Ty C)) : Prop where
  arity_z : arity z = 0
  arity_ne : ∀ c, c ≠ z → arity c = 1
  shape : ∀ c d t, f c d = some t → c ≠ z ∧ ∃ w tl, t = wd w tl ∧ z ∉ d :: w ∧
    (tl = .var 0 ∧ w.length % 2 = 0 ∨ tl = .app z [])

private theorem polar_closed (w : List C) : ∀ neg, Ty.Polar neg (wd w (.app z [])) := by
  induction w with
  | nil => exact fun _ => .app nofun
  | cons c w ih =>
    exact fun _ => .app fun t ht => by rw [List.mem_singleton.1 ht]; exact ih _

private theorem polar_open (w : List C) :
    ∀ neg, (neg = true ↔ w.length % 2 = 0) → Ty.Polar neg (wd w (.var 0)) := by
  induction w with
  | nil => intro neg h; rw [h.2 rfl]; exact .var
  | cons c w ih =>
    intro neg h
    refine .app fun t ht => ?_
    rw [List.mem_singleton.1 ht]
    refine ih _ ?_
    rw [List.length_cons] at h
    cases neg <;> simp at h ⊢ <;> omega

namespace IsUnary
variable (h : IsUnary arity z f)
include h

theorem isType_wd {m : Nat} {w : List C} {t : Ty C} (hw : z ∉ w) (ht : Ty.IsType arity m t) :
    Ty.IsType arity m (wd w t) := by
  induction w with
  | nil => exact ht
  | cons c w ih =>
    refine .app ?_ fun t' ht' => ?_
    · exact (h.arity_ne c fun hc => hw (hc ▸ List.mem_cons_self)).symm
    · rw [List.mem_singleton.1 ht']
      exact ih fun hm => hw (List.mem_cons_of_mem _ hm)

theorem isType_word {m : Nat} {w : List C} (hw : z ∉ w) :
    Ty.IsType arity m (wd w (.app z [])) :=
  h.isType_wd hw (.app h.arity_z.symm nofun)

theorem valid : (ofFun arity classes f).Valid := by
  intro r hr
  obtain ⟨c, d, t, -, hs, rfl⟩ := mem_rules_ofFun.1 hr
  obtain ⟨hc, w, tl, rfl, hw, htl⟩ := h.shape c d t hs
  show Ty.IsType arity (arity c) (wd (d :: w) tl)
  rw [h.arity_ne c hc]
  refine h.isType_wd hw ?_
  rcases htl with ⟨rfl, -⟩ | rfl
  · exact .var (by decide)
  · exact .app h.arity_z.symm nofun

theorem wellFormed : (ofFun arity classes f).WellFormed := by
  intro r hr
  obtain ⟨c, d, t, -, hs, rfl⟩ := mem_rules_ofFun.1 hr
  obtain ⟨-, w, tl, rfl, -, ⟨rfl, hw⟩ | rfl⟩ := h.shape c d t hs
  · exact polar_open (d :: w) false (by rw [List.length_cons]; simp; omega)
  · exact polar_closed (d :: w) false

/-- One step of `⊑`. -/
theorem inh_iff (hc : ∀ c, c ∈ classes) {c : C} {ts : List (Ty C)} {u : Ty C} :
    (ofFun arity classes f).Inh (.app c ts) u ↔
      ∃ t d r, ts = [t] ∧ f c d = some r ∧ u = .app d [r.subst [t]] := by
  constructor
  · intro hi
    cases hi with
    | intro hr hl =>
      obtain ⟨c, d, t, -, hs, rfl⟩ := mem_rules_ofFun.1 hr
      have hl : ts.length = arity c := hl
      rw [h.arity_ne c (h.shape c d t hs).1] at hl
      obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 hl
      exact ⟨t₀, d, t, rfl, hs, by simp⟩
  · rintro ⟨t, d, r, rfl, hs, rfl⟩
    have := Inh.intro (ct := ofFun arity classes f) (r := ⟨c, d, [r]⟩) (ts := [t])
      (mem_rules_ofFun.2 ⟨c, d, r, ⟨hc c, hc d⟩, hs, rfl⟩)
      (h.arity_ne c (h.shape c d r hs).1).symm
    simpa using this

end IsUnary

end ClassTable

end JavaTS
