import JavaTS.OfFun
import JavaTS.Direct.Reduction

/-
The inheritance relation `⊑*` of the class table of the direct reduction.
The inheritance graph has no walks longer than one arc.
-/
namespace JavaTS.Direct

open Cls ClassTable

variable {Q Γ : Type}

theorem not_mem_enc (as : List Γ) : Z ∉ enc (Q := Q) as := by
  induction as with
  | nil => simp [enc]
  | cons a as ih => simp [enc, ih]

variable [DecidableEq Q] (tm : TM Q Γ)

/-- Classes that have a superclass are not superclasses. -/
theorem sup?_stuck {c d e : Cls Q Γ} {r : Ty (Cls Q Γ)} (h : sup? tm c d = some r) :
    sup? tm d e = none := by
  cases c <;> cases d <;> first | rfl | simp [sup?] at h

/-- Every rule is `C x ⊑ D w x` with `w` of even length, or `C x ⊑ D w Z`. -/
theorem isUnary : IsUnary arity Z (sup? tm) where
  arity_z := rfl
  arity_ne c hc := by cases c <;> first | rfl | contradiction
  shape c d t h := by
    have shape : ∀ {d : Cls Q Γ} (w : List (Cls Q Γ)) (tl : Ty (Cls Q Γ)),
        Z ∉ d :: w → (tl = .var 0 ∧ w.length % 2 = 0 ∨ tl = .app Z []) →
        ∃ w' tl', wd w tl = wd w' tl' ∧ Z ∉ d :: w' ∧
          (tl' = .var 0 ∧ w'.length % 2 = 0 ∨ tl' = .app Z []) :=
      fun w tl hw htl => ⟨w, tl, rfl, hw, htl⟩
    cases c <;> cases d <;> try (simp [sup?] at h; done)
    case St.Lt d s a =>
      refine ⟨nofun, ?_⟩
      simp only [sup?] at h
      split at h <;> injection h with h <;> subst h
      · exact shape [A] _ (by simp) (.inr rfl)
      · split
        · exact shape [C, St d _, Lt _, P] _ (by simp) (.inl ⟨rfl, by simp⟩)
        · split
          · exact shape [S d.flip _, N, Lt _, P] _ (by simp) (.inl ⟨rfl, by simp⟩)
          · exact shape [T d.flip _ _, N] _ (by simp) (.inl ⟨rfl, by simp⟩)
    all_goals
      refine ⟨nofun, ?_⟩
      injection h with h
      subst h
    case P.C => exact shape [] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case P.T d s b => exact shape [N, St d s, Lt (some b), P] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case P.S d s => exact shape [N, St d s] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case P.A => exact shape [] _ (by simp) (.inr rfl)
    case E.C => exact shape [Lt none, E] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case E.T d s b =>
      exact shape [N, St d s, Lt (some b), P, Lt none, E] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case E.S d s => exact shape [N, St d s, Lt none, E] _ (by simp) (.inl ⟨rfl, by simp⟩)
    case E.A => exact shape [] _ (by simp) (.inr rfl)

variable [Enumerated Q] [Enumerated Γ]

omit [DecidableEq Q] in
theorem mem_classes (c : Cls Q Γ) : c ∈ classes := by
  rcases c with _ | _ | _ | _ | _ | _ | a | ⟨d, s⟩ | ⟨d, s, b⟩ | ⟨d, s⟩
  case Lt => cases a <;> simp [classes, Enumerated.complete]
  case St | T | S => all_goals cases d <;> simp [classes, Enumerated.complete]
  all_goals simp [classes]

theorem inh_iff {c : Cls Q Γ} {ts : List (Ty (Cls Q Γ))} {u : Ty (Cls Q Γ)} :
    (table tm).Inh (.app c ts) u ↔
      ∃ t d r, ts = [t] ∧ sup? tm c d = some r ∧ u = .app d [r.subst [t]] :=
  (isUnary tm).inh_iff mem_classes

/-- `⊑*` consists of walks of length 0 or 1. -/
theorem star_iff {c : Cls Q Γ} {ts : List (Ty (Cls Q Γ))} {u : Ty (Cls Q Γ)} :
    Star (table tm).Inh (.app c ts) u ↔
      u = .app c ts ∨ ∃ t d r, ts = [t] ∧ sup? tm c d = some r ∧ u = .app d [r.subst [t]] := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | ⟨t, d, r, rfl, hr, rfl⟩
      · exact .inr ((inh_iff tm).1 hbc)
      · obtain ⟨_, _, _, -, hr', -⟩ := (inh_iff tm).1 hbc
        rw [sup?_stuck tm hr] at hr'
        cases hr'
  · rintro (rfl | h)
    · exact .refl
    · exact .single ((inh_iff tm).2 h)

variable {tm}

/-- A rule `C x ⊑ D r` gives the only way from `C` to `D`. -/
theorem star_sup? {c e : Cls Q Γ} {r t t' : Ty (Cls Q Γ)} (h : sup? tm c e = some r) :
    Star (table tm).Inh (.app c [t]) (.app e [t']) ↔ t' = r.subst [t] := by
  rw [star_iff]
  constructor
  · rintro (h' | ⟨_, _, r', ht, hr', h'⟩)
    · cases h'
      rw [sup?_stuck tm h] at h
      cases h
    · cases ht
      cases h'
      rw [h] at hr'
      cases hr'
      rfl
  · rintro rfl
    exact .inr ⟨t, e, r, rfl, h, rfl⟩

theorem star_N {t t' : Ty (Cls Q Γ)} :
    Star (table tm).Inh (.app N [t]) (.app N [t']) ↔ t' = wd [] t := by
  simp [star_iff, sup?, eq_comm]

end JavaTS.Direct
