import JavaTS.Direct.Table

/-
The class table of the direct reduction is one that Java accepts: its rules are well-scoped,
it is well-formed in the sense of Kennedy and Pierce,
and it has no multiple instantiation inheritance.
-/
namespace JavaTS.Direct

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
    rcases h with h | ⟨t, d, r, rfl, hr, h⟩ <;>
      rcases h' with h' | ⟨t', d', r', ht', hr', h'⟩ <;>
      cases h <;> cases h' <;> (try cases ht')
    · rfl
    · rw [sup?_stuck tm hr'] at hr'
      cases hr'
    · rw [sup?_stuck tm hr] at hr
      cases hr
    · rw [hr] at hr'
      cases hr'
      rfl

/-- The types of the query are closed types of the class table. -/
theorem isType_query (input : List Γ) :
    Ty.IsType (table tm).arity 0 (subtype tm input) ∧
      Ty.IsType (table tm).arity 0 (supertype : Ty (Cls Q Γ)) :=
  ⟨(isUnary tm).isType_word (by simp [not_mem_enc]), (isUnary tm).isType_word (not_mem_enc _)⟩

end JavaTS.Direct
