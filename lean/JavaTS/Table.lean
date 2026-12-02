import JavaTS.Basic
import JavaTS.Reduction

/-
The inheritance relation `⊑*` of the class table of Fig. 4.
The inheritance graph has no walks longer than two arcs, and
its walks are determined by their endpoints.
-/
namespace JavaTS

open Cls ClassTable

variable {Q Γ : Type}

@[simp] theorem wd_nil (t : Ty (Cls Q Γ)) : wd [] t = t := rfl

@[simp] theorem wd_cons (c : Cls Q Γ) (w : List (Cls Q Γ)) (t : Ty (Cls Q Γ)) :
    wd (c :: w) t = .app c [wd w t] := rfl

theorem wd_append (w w' : List (Cls Q Γ)) (t : Ty (Cls Q Γ)) :
    wd (w ++ w') t = wd w (wd w' t) := by
  induction w <;> simp [*]

theorem word_cons (c : Cls Q Γ) (w : List (Cls Q Γ)) : word (c :: w) = .app c [word w] := rfl

theorem wd_word (w u : List (Cls Q Γ)) : wd w (word u) = word (w ++ u) :=
  (wd_append w u _).symm

@[simp] theorem subst_app_one (σ : List (Ty (Cls Q Γ))) (c : Cls Q Γ) (t : Ty (Cls Q Γ)) :
    (Ty.app c [t]).subst σ = .app c [t.subst σ] := by
  simp [Ty.subst]

@[simp] theorem subst_wd (σ : List (Ty (Cls Q Γ))) (w : List (Cls Q Γ)) (t : Ty (Cls Q Γ)) :
    (wd w t).subst σ = wd w (t.subst σ) := by
  induction w <;> simp [*]

@[simp] theorem subst_var_zero (t : Ty (Cls Q Γ)) : (Ty.var 0).subst [t] = t := by
  simp [Ty.subst]

@[simp] theorem subst_closed (σ : List (Ty (Cls Q Γ))) (c : Cls Q Γ) :
    (Ty.app c []).subst σ = .app c [] := by
  simp [Ty.subst]

theorem pad_enc (xs ys : List (Cls Q Γ)) : pad xs ++ enc ys = enc (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons X xs ih => simp [enc, pad] at ih ⊢; exact ih

variable [DecidableEq Q] (tm : TM Q Γ)

/-- No class reachable in one step has a rule, except `E`. -/
theorem sup?_chain {c d e : Cls Q Γ} {r r' : Ty (Cls Q Γ)}
    (h : sup? tm c d = some r) (h' : sup? tm d e = some r') : d = E := by
  cases d <;> first | rfl | (exfalso; cases c <;> cases e <;> simp [sup?] at h h')

theorem sup?_E {d : Cls Q Γ} {r : Ty (Cls Q Γ)} (h : sup? tm E d = some r) :
    ∃ d' s, d = Qt d' s := by
  cases d <;> simp [sup?] at h ⊢

theorem sup?_ne_Z {c d : Cls Q Γ} {r : Ty (Cls Q Γ)} (h : sup? tm c d = some r) :
    c ≠ Z ∧ d ≠ Z := by
  cases c <;> cases d <;> simp [sup?] at h ⊢

section
variable [Enumerated Q] [Enumerated Γ]

omit [DecidableEq Q] in
theorem mem_classes (c : Cls Q Γ) : c ∈ classes := by
  rcases c with _ | _ | _ | d | a | ⟨d, s⟩ | ⟨d, s⟩ | ⟨d, s⟩
  case Lt => cases a <;> simp [classes, Enumerated.complete]
  case M | Qw | Qh | Qt => all_goals cases d <;> simp [classes, Enumerated.complete]
  all_goals simp [classes]

theorem mem_rules {r : Rule (Cls Q Γ)} :
    r ∈ (table tm).rules ↔ ∃ c d t, sup? tm c d = some t ∧ r = ⟨c, d, [t]⟩ := by
  simp only [table, List.mem_flatMap, List.mem_filterMap, mem_classes, true_and,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, d, t, h, rfl⟩
    exact ⟨c, d, t, h, rfl⟩
  · rintro ⟨c, d, t, h, rfl⟩
    exact ⟨c, d, t, h, rfl⟩

theorem arity_of_sup? {c d : Cls Q Γ} {r : Ty (Cls Q Γ)} (h : sup? tm c d = some r) :
    (table tm).arity c = 1 := by
  have := (sup?_ne_Z tm h).1
  cases c <;> first | rfl | contradiction

/-- One step of `⊑`: unary classes only, and at most one rule for each pair of classes. -/
theorem inh_iff {c : Cls Q Γ} {ts : List (Ty (Cls Q Γ))} {u : Ty (Cls Q Γ)} :
    (table tm).Inh (.app c ts) u ↔
      ∃ t d r, ts = [t] ∧ sup? tm c d = some r ∧ u = .app d [r.subst [t]] := by
  constructor
  · intro h
    cases h with
    | intro hr hl =>
      obtain ⟨c, d, t, hs, rfl⟩ := (mem_rules tm).1 hr
      rw [arity_of_sup? tm hs] at hl
      obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 hl
      exact ⟨t₀, d, t, rfl, hs, by simp⟩
  · rintro ⟨t, d, r, rfl, hs, rfl⟩
    have := Inh.intro (ct := table tm) (r := ⟨c, d, [r]⟩) (ts := [t])
      ((mem_rules tm).2 ⟨c, d, r, hs, rfl⟩) (by simp [arity_of_sup? tm hs])
    simpa using this

theorem star_var {x : Nat} {u : Ty (Cls Q Γ)} (h : Star (table tm).Inh (.var x) u) :
    u = .var x := by
  induction h with
  | refl => rfl
  | tail _ h ih => subst ih; cases h

/-- `⊑*` consists of walks of length 0, 1, or 2; the latter go through `E`. -/
theorem star_iff {c : Cls Q Γ} {ts : List (Ty (Cls Q Γ))} {u : Ty (Cls Q Γ)} :
    Star (table tm).Inh (.app c ts) u ↔
      u = .app c ts ∨ ∃ t, ts = [t] ∧
        ((∃ d r, sup? tm c d = some r ∧ u = .app d [r.subst [t]]) ∨
         (∃ d r r', sup? tm c E = some r ∧ sup? tm E d = some r' ∧
            u = .app d [r'.subst [r.subst [t]]])) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | ⟨t, rfl, ⟨d, r, hr, rfl⟩ | ⟨d, r, r', hr, hr', rfl⟩⟩
      · obtain ⟨t, d, r, rfl, hr, rfl⟩ := (inh_iff tm).1 hbc
        exact .inr ⟨t, rfl, .inl ⟨d, r, hr, rfl⟩⟩
      · obtain ⟨t', d', r', ht, hr', rfl⟩ := (inh_iff tm).1 hbc
        cases ht
        cases sup?_chain tm hr hr'
        exact .inr ⟨t, rfl, .inr ⟨d', r, r', hr, hr', rfl⟩⟩
      · obtain ⟨t', d', r'', -, hr'', rfl⟩ := (inh_iff tm).1 hbc
        obtain ⟨d₀, s₀, rfl⟩ := sup?_E tm hr'
        simp [sup?] at hr''
  · rintro (rfl | ⟨t, rfl, ⟨d, r, hr, rfl⟩ | ⟨d, r, r', hr, hr', rfl⟩⟩)
    · exact .refl
    · exact .single ((inh_iff tm).2 ⟨t, d, r, rfl, hr, rfl⟩)
    · exact .tail (.single ((inh_iff tm).2 ⟨t, E, r, rfl, hr, rfl⟩))
        ((inh_iff tm).2 ⟨_, d, r', rfl, hr', rfl⟩)

variable {tm} {d : Dir} {s s' : Q} {a : Option Γ} {b : Γ} {mv : Move} {t t' : Ty (Cls Q Γ)}

/-- `star_iff` between two given unary types. -/
theorem star_app_iff {c e : Cls Q Γ} :
    Star (table tm).Inh (.app c [t]) (.app e [t']) ↔
      (c = e ∧ t' = t) ∨ (∃ r, sup? tm c e = some r ∧ t' = r.subst [t]) ∨
        (∃ r r', sup? tm c E = some r ∧ sup? tm E e = some r' ∧
          t' = r'.subst [r.subst [t]]) := by
  rw [star_iff]
  constructor
  · rintro (h | ⟨_, h, ⟨_, r, hr, h'⟩ | ⟨_, r, r', hr, hr', h'⟩⟩)
    · cases h; exact .inl ⟨rfl, rfl⟩
    · cases h; cases h'; exact .inr (.inl ⟨r, hr, rfl⟩)
    · cases h; cases h'; exact .inr (.inr ⟨r, r', hr, hr', rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, r', hr, hr', rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨t, rfl, .inl ⟨e, r, hr, rfl⟩⟩
    · exact .inr ⟨t, rfl, .inr ⟨e, r, r', hr, hr', rfl⟩⟩

/-! The instantiations of `⊑*` that the simulation uses. -/

theorem star_N : Star (table tm).Inh (.app N [t]) (.app N [t']) ↔ t' = wd [] t := by
  simp [star_app_iff, sup?]

theorem star_pass_Lt :
    Star (table tm).Inh (.app (Qw d s) [t]) (.app (Lt a) [t']) ↔
      t' = wd [N, Qw d s, Lt a, N] t := by
  simp [star_app_iff, sup?, eq_comm]

theorem star_pass_M :
    Star (table tm).Inh (.app (Qw d s) [t]) (.app (M d.flip) [t']) ↔
      t' = wd [N, Qw d s, M d.flip, N] t := by
  cases d <;> simp [star_app_iff, sup?, Dir.flip, eq_comm]

theorem star_hit :
    Star (table tm).Inh (.app (Qw d s) [t]) (.app (M d) [t']) ↔ t' = wd [N, Qh d s] t := by
  simp [star_app_iff, sup?, eq_comm]

theorem star_turn₁ (hs : s ≠ tm.halt) :
    Star (table tm).Inh (.app (Qw d s) [t]) (.app E [t']) ↔ t' = wd [Qt d s, N] t := by
  simp [star_app_iff, sup?, hs, eq_comm]

theorem star_turn₂ :
    Star (table tm).Inh (.app E [t]) (.app (Qt d s) [t']) ↔
      t' = wd [N, Qw d.flip s, E, E] t := by
  simp [star_app_iff, sup?, eq_comm]

theorem star_head (hδ : tm.δ s a = (s', b, mv)) :
    Star (table tm).Inh (.app (Qh d s) [t]) (.app (Lt a) [t']) ↔
      t' = wd (N :: Qw d s' :: pad (headItems d a b mv)) t := by
  simp [star_app_iff, sup?, hδ, eq_comm]

theorem star_halt :
    Star (table tm).Inh (.app (Qw d tm.halt) [t]) (.app E [word [E]]) := by
  simp [star_app_iff, sup?, word]

end

end JavaTS
