import JavaTS.Tape

/-
Theorem 1 of the paper, as a reduction from the halting problem:
a Turing machine halts on an input if and only if a subtyping query holds.
-/
namespace JavaTS

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ] {tm : TM Q Γ}

theorem holds_of_halts {c : Cfg Q Γ} {q : Query Q Γ} (hv : Valid c) (hq : Canon c q) {n : Nat}
    (h : (tm.run n c).state = tm.halt) : Holds tm q := by
  induction n generalizing c q with
  | zero => exact holds_of_halt hq h
  | succ n ih =>
    by_cases hs : c.state = tm.halt
    · exact holds_of_halt hq hs
    · obtain ⟨q', hq', hl⟩ := sim hv hq hs
      exact hl.back (ih (valid_step tm hv) hq' h)

theorem halts_of_holdsN (n : Nat) {c : Cfg Q Γ} {q : Query Q Γ} (hv : Valid c) (hq : Canon c q)
    (h : HoldsN tm n q) : ∃ k, (tm.run k c).state = tm.halt := by
  by_cases hs : c.state = tm.halt
  · exact ⟨0, hs⟩
  · obtain ⟨q', hq', hl⟩ := sim hv hq hs
    obtain ⟨m, hm, h'⟩ := hl.fwd n h
    obtain ⟨k, hk⟩ := halts_of_holdsN m (valid_step tm hv) hq' h'
    exact ⟨k + 1, hk⟩
termination_by n

/-- **Theorem 1.** The Turing machine `tm` halts on `input` if and only if
`subtype tm input <: supertype` according to the class table `table tm`. -/
theorem main (tm : TM Q Γ) (input : List Γ) :
    tm.Halts input ↔ (table tm).Sub (subtype tm input) supertype := by
  constructor
  · rintro ⟨n, hn⟩
    exact holds_of_halts (valid_start tm input) (canon_start tm input) hn
  · intro h
    obtain ⟨n, hn⟩ := Sub.subN h
    exact halts_of_holdsN n (valid_start tm input) (canon_start tm input) hn

end JavaTS
