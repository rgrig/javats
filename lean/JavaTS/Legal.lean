import JavaTS.Table

/-
The class table of Fig. 4 is one that Java accepts: its rules are well-scoped,
it is well-formed in the sense of Kennedy and Pierce,
and it has no multiple instantiation inheritance.
-/
namespace JavaTS

open Cls ClassTable

variable {Q Γ : Type}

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

private theorem polar_closed (w : List (Cls Q Γ)) :
    ∀ neg, Ty.Polar neg (wd w (.app Z [])) := by
  induction w with
  | nil => exact fun _ => .app nofun
  | cons c w ih =>
    exact fun _ => .app fun t ht => by rw [List.mem_singleton.1 ht]; exact ih _

private theorem polar_open (w : List (Cls Q Γ)) :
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

variable [DecidableEq Q] (tm : TM Q Γ)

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

theorem sup?_irrefl {c : Cls Q Γ} {r : Ty (Cls Q Γ)} : sup? tm c c ≠ some r := by
  cases c <;> simp [sup?]

theorem sup?_Qt {c : Cls Q Γ} {d : Dir} {s : Q} {r : Ty (Cls Q Γ)}
    (h : sup? tm c (Qt d s) = some r) : c = E := by
  cases c <;> simp [sup?] at h ⊢

variable [Enumerated Q] [Enumerated Γ]

theorem isType_wd {m : Nat} {w : List (Cls Q Γ)} {t : Ty (Cls Q Γ)} (hw : Z ∉ w)
    (ht : Ty.IsType (table tm).arity m t) : Ty.IsType (table tm).arity m (wd w t) := by
  induction w with
  | nil => exact ht
  | cons c w ih =>
    have hc : c ≠ Z := fun h => hw (h ▸ List.mem_cons_self)
    refine .app ?_ fun t' ht' => ?_
    · cases c <;> first | rfl | contradiction
    · rw [List.mem_singleton.1 ht']
      exact ih fun h => hw (List.mem_cons_of_mem _ h)

theorem table_valid : (table tm).Valid := by
  intro r hr
  obtain ⟨c, d, t, hs, rfl⟩ := (mem_rules tm).1 hr
  obtain ⟨w, tl, rfl, hw, htl⟩ := sup?_shape tm hs
  show Ty.IsType _ ((table tm).arity c) (wd (d :: w) tl)
  rw [arity_of_sup? tm hs]
  refine isType_wd tm (fun h => ?_) ?_
  · rcases List.mem_cons.1 h with h | h
    · exact (sup?_ne_Z tm hs).2 h.symm
    · exact hw h
  · rcases htl with ⟨rfl, -⟩ | rfl
    · exact .var (by decide)
    · exact .app rfl nofun

theorem table_wellFormed : (table tm).WellFormed := by
  intro r hr
  obtain ⟨c, d, t, hs, rfl⟩ := (mem_rules tm).1 hr
  obtain ⟨w, tl, rfl, -, ⟨rfl, hw⟩ | rfl⟩ := sup?_shape tm hs
  · exact polar_open (d :: w) false (by rw [List.length_cons]; simp; omega)
  · exact polar_closed (d :: w) false

theorem table_noMultipleInstantiation : (table tm).NoMultipleInstantiation := by
  intro t c as as' h h'
  cases t with
  | var x => cases star_var tm h
  | app c₀ ts =>
    rw [star_iff] at h h'
    rcases h with h | ⟨t, rfl, ⟨d, r, hr, h⟩ | ⟨d, r, r', hr, hr', h⟩⟩ <;>
      rcases h' with h' | ⟨t', ht', ⟨d', r₁, hr₁, h'⟩ | ⟨d', r₁, r₁', hr₁, hr₁', h'⟩⟩ <;>
      cases h <;> cases h' <;> (try cases ht')
    · rfl
    · exact absurd hr₁ (sup?_irrefl tm)
    · cases sup?_chain tm hr₁' hr₁
      exact absurd hr₁ (sup?_irrefl tm)
    · exact absurd hr (sup?_irrefl tm)
    · rw [hr] at hr₁
      cases hr₁
      rfl
    · obtain ⟨_, _, rfl⟩ := sup?_E tm hr₁'
      cases sup?_Qt tm hr
      exact absurd hr₁ (sup?_irrefl tm)
    · cases sup?_chain tm hr' hr
      exact absurd hr (sup?_irrefl tm)
    · obtain ⟨_, _, rfl⟩ := sup?_E tm hr'
      cases sup?_Qt tm hr₁
      exact absurd hr (sup?_irrefl tm)
    · rw [hr] at hr₁
      rw [hr'] at hr₁'
      cases hr₁
      cases hr₁'
      rfl

/-- The types of the query are closed types of the class table. -/
theorem isType_query (input : List Γ) :
    Ty.IsType (table tm).arity 0 (subtype tm input) ∧
      Ty.IsType (table tm).arity 0 (supertype : Ty (Cls Q Γ)) := by
  have hZ : Ty.IsType (table tm).arity 0 (.app Z []) := .app rfl nofun
  have henc : ∀ xs : List (Cls Q Γ), Z ∉ xs → Z ∉ enc xs := fun xs h => by
    simpa [enc] using not_mem_pad h
  refine ⟨isType_wd tm ?_ hZ, isType_wd tm (henc _ (by simp)) hZ⟩
  have := henc (Lt none :: input.reverse.map (fun a => Lt (some a)) ++ [M .L, Lt none])
    (by simp)
  simpa using this

end JavaTS
