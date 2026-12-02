import JavaTS.Sweep.Tape

/-
Theorem 1 of the paper, as a reduction from the halting problem:
a Turing machine halts on an input if and only if a subtyping query holds.
-/
namespace JavaTS.Sweep

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ]

/-- **Theorem 1.** The Turing machine `tm` halts on `input` if and only if
`subtype tm input <: supertype` according to the class table `table tm`. -/
theorem main (tm : TM Q Γ) (input : List Γ) :
    tm.Halts input ↔ (table tm).Sub (subtype tm input) supertype :=
  halts_iff_holds (Inv := fun c q => Valid c ∧ Canon c q)
    (fun _ _ h hs => holds_of_halt h.2 hs)
    (fun _ _ h hs => let ⟨q', hq', hl⟩ := sim h.1 h.2 hs; ⟨q', ⟨valid_step tm h.1, hq'⟩, hl⟩)
    ⟨valid_start tm input, canon_start tm input⟩

end JavaTS.Sweep
