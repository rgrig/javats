import JavaTS.OfFun
import JavaTS.Sweep.Reduction

/-
The inheritance relation `⊑*` of the class table of Fig. 4.
The inheritance graph has no walks longer than two arcs, and
its walks are determined by their endpoints.
-/
namespace JavaTS.Sweep

open Cls ClassTable

variable {Q Γ : Type}

theorem pad_enc (xs ys : List (Cls Q Γ)) : pad xs ++ enc ys = enc (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons X xs ih => simp [enc, pad] at ih ⊢; exact ih

theorem not_mem_pad {xs : List (Cls Q Γ)} (h : Z ∉ xs) : Z ∉ pad xs := by
  induction xs with
  | nil => exact h
  | cons X xs ih =>
    simp only [pad, List.mem_cons, not_or] at h ⊢
    exact ⟨h.1, nofun, ih h.2⟩

theorem length_pad (xs : List (Cls Q Γ)) : (pad xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons X xs ih => simp only [pad, List.length_cons, ih]; omega

theorem not_mem_headItems (d : Dir) (a : Option Γ) (b : Γ) (mv : Move) :
    Z ∉ headItems (Q := Q) d a b mv := by
  cases a <;> cases mv <;> cases d <;> simp [headItems, Dir.toMove]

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

theorem sup?_irrefl {c : Cls Q Γ} {r : Ty (Cls Q Γ)} : sup? tm c c ≠ some r := by
  cases c <;> simp [sup?]

theorem sup?_Qt {c : Cls Q Γ} {d : Dir} {s : Q} {r : Ty (Cls Q Γ)}
    (h : sup? tm c (Qt d s) = some r) : c = E := by
  cases c <;> simp [sup?] at h ⊢

/-- Every rule is `C x ⊑ D w x` with `w` of even length, or `C x ⊑ D w Z`. -/
theorem sup?_shape {c d : Cls Q Γ} {t : Ty (Cls Q Γ)} (h : sup? tm c d = some t) :
    ∃ w tl, t = wd w tl ∧ Z ∉ w ∧ (tl = .var 0 ∧ w.length % 2 = 0 ∨ tl = .app Z []) := by
  cases c <;> cases d <;> try (simp [sup?] at h; done)
  all_goals injection h with h; subst h
  case Qw.M d s d' =>
    by_cases hd : d' = d
    · exact ⟨[N, Qh d s], _, by simp [hd], by simp, .inl ⟨rfl, by simp⟩⟩
    · exact ⟨[N, Qw d s, M d', N], _, by simp [hd], by simp, .inl ⟨rfl, by simp⟩⟩
  case Qw.Lt d s a => exact ⟨[N, Qw d s, Lt a, N], _, rfl, by simp, .inl ⟨rfl, by simp⟩⟩
  case Qw.E d s =>
    by_cases hs : s = tm.halt
    · exact ⟨[E], _, by simp [hs], by simp, .inr rfl⟩
    · exact ⟨[Qt d s, N], _, by simp [hs], by simp, .inl ⟨rfl, by simp⟩⟩
  case E.Qt d s => exact ⟨[N, Qw d.flip s, E, E], _, rfl, by simp, .inl ⟨rfl, by simp⟩⟩
  case Qh.Lt d s a =>
    refine ⟨N :: Qw d (tm.δ s a).1 :: pad (headItems d a (tm.δ s a).2.1 (tm.δ s a).2.2), _,
      rfl, ?_, .inl ⟨rfl, ?_⟩⟩
    · simpa using not_mem_pad (not_mem_headItems d a _ _)
    · simp only [List.length_cons, length_pad]; omega

theorem isUnary : IsUnary arity Z (sup? tm) where
  arity_z := rfl
  arity_ne c hc := by cases c <;> first | rfl | contradiction
  shape c d t h := by
    obtain ⟨w, tl, rfl, hw, htl⟩ := sup?_shape tm h
    refine ⟨(sup?_ne_Z tm h).1, w, tl, rfl, fun hm => ?_, htl⟩
    rcases List.mem_cons.1 hm with hm | hm
    · exact (sup?_ne_Z tm h).2 hm.symm
    · exact hw hm

section
variable [Enumerated Q] [Enumerated Γ]

omit [DecidableEq Q] in
theorem mem_classes (c : Cls Q Γ) : c ∈ classes := by
  rcases c with _ | _ | _ | d | a | ⟨d, s⟩ | ⟨d, s⟩ | ⟨d, s⟩
  case Lt => cases a <;> simp [classes, Enumerated.complete]
  case M | Qw | Qh | Qt => all_goals cases d <;> simp [classes, Enumerated.complete]
  all_goals simp [classes]

/-- One step of `⊑`: unary classes only, and at most one rule for each pair of classes. -/
theorem inh_iff {c : Cls Q Γ} {ts : List (Ty (Cls Q Γ))} {u : Ty (Cls Q Γ)} :
    (table tm).Inh (.app c ts) u ↔
      ∃ t d r, ts = [t] ∧ sup? tm c d = some r ∧ u = .app d [r.subst [t]] :=
  (isUnary tm).inh_iff mem_classes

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
    Star (table tm).Inh (.app (Qw d tm.halt) [t]) (.app E [wd [E] (.app Z [])]) := by
  simp [star_app_iff, sup?]

end

end JavaTS.Sweep
