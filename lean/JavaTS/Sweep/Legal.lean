import JavaTS.Sweep.Table

/-
The class table of Fig. 4 is one that Java accepts: its rules are well-scoped,
it is well-formed in the sense of Kennedy and Pierce,
and it has no multiple instantiation inheritance.
-/
namespace JavaTS.Sweep

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ] (tm : TM Q Γ)

theorem table_valid : (table tm).Valid := (isUnary tm).valid

theorem table_wellFormed : (table tm).WellFormed := (isUnary tm).wellFormed

theorem table_noMultipleInstantiation : (table tm).NoMultipleInstantiation := by
  intro t c as as' h h'
  cases t with
  | var x => cases star_var h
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
  have henc : ∀ xs : List (Cls Q Γ), Z ∉ xs → Z ∉ enc xs := fun xs h => by
    simpa [enc] using not_mem_pad h
  refine ⟨(isUnary tm).isType_word ?_, (isUnary tm).isType_word (henc _ (by simp))⟩
  have := henc (Lt none :: input.reverse.map (fun a => Lt (some a)) ++ [M .L, Lt none])
    (by simp)
  simpa using this

end JavaTS.Sweep
