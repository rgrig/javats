import JavaTS.Simulation

/-
The invariant that relates configurations of the Turing machine to subtyping queries,
and its preservation by one step of the Turing machine.

Fig. 3 of the paper lists the configurations met during a sweep over the tape.
For the proof it suffices to look at the subtyping machine at the end of each sweep,
when its head has just reached an end of the tape (`Canon`).
-/
namespace JavaTS

open Cls ClassTable

variable {Q Γ : Type}

theorem Dir.flip_flip (d : Dir) : d.flip.flip = d := by cases d <;> rfl

/-- The cells of the tape on one side of the Turing machine head, nearest first, with the end
marker `#` (`none`) last. When the Turing machine scans a blank, its head is on an end
marker: the left one if the left part of the tape is empty, and the right one otherwise.
Then there are no cells on that side. -/
def side (c : Cfg Q Γ) : Dir → List (Option Γ)
  | .L =>
    match c.cur, c.left with
    | none, [] => []
    | _, l => l.map some ++ [none]
  | .R =>
    match c.cur, c.left with
    | none, _ :: _ => []
    | _, _ => c.right.map some ++ [none]

/-- A blank is scanned only at an end of the tape. All reachable configurations are valid. -/
def Valid (c : Cfg Q Γ) : Prop := c.cur = none → c.left = [] ∨ c.right = []

/-- The tape behind `Q^{wd}` when it reaches the `d` end, the nearest cell first,
in case the marker is on the `d` side of the scanned cell. -/
def stackNear (c : Cfg Q Γ) (d : Dir) : List (Cls Q Γ) :=
  (side c d).reverse.map Lt ++ M d.flip :: Lt c.cur :: (side c d.flip).map Lt

/-- As `stackNear`, in case the marker is on the other side of the scanned cell. -/
def stackFar (c : Cfg Q Γ) (d : Dir) : List (Cls Q Γ) :=
  (side c d).reverse.map Lt ++ Lt c.cur :: M d :: (side c d.flip).map Lt

/-- The queries that represent the configuration `c`: the head of the subtyping machine is
at an end of the tape, and a marker stands next to the cell that the Turing machine scans,
with a cell on its other side. -/
inductive Canon (c : Cfg Q Γ) : Query Q Γ → Prop
  | near (d : Dir) : side c d ≠ [] → Canon c (Qw d c.state :: enc (stackNear c d), enc [])
  | far (d : Dir) : side c d.flip ≠ [] → Canon c (Qw d c.state :: enc (stackFar c d), enc [])

theorem stackFar_reverse (c : Cfg Q Γ) (d : Dir) :
    (stackFar c d).reverse = stackNear c d.flip := by
  simp [stackFar, stackNear, Dir.flip_flip, List.map_reverse]

theorem valid_step (tm : TM Q Γ) {c : Cfg Q Γ} (hv : Valid c) : Valid (tm.step c) := by
  obtain ⟨s, l, cur, r⟩ := c
  rcases hδ : tm.δ s cur with ⟨s', b, mv⟩
  cases mv <;> cases l <;> cases r <;> simp_all [TM.step, Valid]

theorem valid_start (tm : TM Q Γ) (input : List Γ) : Valid (tm.start input) :=
  fun _ => .inl rfl

/-- After `Q^e` has processed the scanned cell and `Q^{we}` has reached the end of the tape,
the tape represents the next configuration of the Turing machine. -/
theorem canon_after (tm : TM Q Γ) (c : Cfg Q Γ) (e : Dir) {s' : Q} {b : Γ} {mv : Move}
    (hv : Valid c) (hB : side c e.flip ≠ []) (hδ : tm.δ c.state c.cur = (s', b, mv)) :
    Canon (tm.step c)
      (Qw e s' :: enc (((side c e).map Lt).reverse ++
        (headItems e c.cur b mv ++ (side c e.flip).map Lt)), enc []) := by
  have hs : (tm.step c).state = s' := by
    obtain ⟨s, l, cur, r⟩ := c
    cases mv <;> cases l <;> cases r <;> simp_all [TM.step]
  have key : ((side c e).map Lt).reverse ++ (headItems e c.cur b mv ++ (side c e.flip).map Lt)
        = stackNear (tm.step c) e ∧ side (tm.step c) e ≠ [] ∨
      ((side c e).map Lt).reverse ++ (headItems e c.cur b mv ++ (side c e.flip).map Lt)
        = stackFar (tm.step c) e ∧ side (tm.step c) e.flip ≠ [] := by
    obtain ⟨s, l, cur, r⟩ := c
    cases e <;> cases mv <;> cases cur <;> cases l <;> cases r <;>
      simp_all [TM.step, side, stackNear, stackFar, headItems, Valid, Dir.flip, Dir.toMove]
  rcases key with ⟨h, hne⟩ | ⟨h, hne⟩
  · rw [h, ← hs]; exact .near e hne
  · rw [h, ← hs]; exact .far e hne

theorem pass_letters (d : Dir) (l : List (Option Γ)) : ∀ X ∈ l.map (Lt (Q := Q)), Pass d X := by
  intro X hX
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hX
  exact .inr ⟨a, rfl⟩

theorem canon_start (tm : TM Q Γ) (input : List Γ) :
    Canon (tm.start input)
      (Qw .R tm.init ::
        enc (Lt none :: input.reverse.map (fun a => Lt (some a)) ++ [M .L, Lt none]), enc []) := by
  have e : Lt none :: input.reverse.map (fun a => Lt (Q := Q) (some a)) ++ [M .L, Lt none]
      = stackNear (tm.start input) .R := by
    simp [stackNear, side, TM.start, Dir.flip, List.map_reverse]
  rw [e]
  exact .near .R (by simp [side, TM.start])

variable [DecidableEq Q] [Enumerated Q] [Enumerated Γ] {tm : TM Q Γ}

/-- The head turns, sweeps to the marker, processes the scanned cell,
and sweeps on to the other end of the tape. -/
theorem sim_near (c : Cfg Q Γ) (d : Dir) (hv : Valid c) (hne : side c d ≠ [])
    (hs : c.state ≠ tm.halt) :
    ∃ q, Canon (tm.step c) q ∧ LeadsLt tm (Qw d c.state :: enc (stackNear c d), enc []) q := by
  rcases hδ : tm.δ c.state c.cur with ⟨s', b, mv⟩
  have hB : side c d.flip.flip ≠ [] := by rwa [Dir.flip_flip]
  refine ⟨_, canon_after tm c d.flip hv hB hδ, ?_⟩
  have h₁ := turn (d := d) hs (enc (stackNear c d))
  have h₂ := sweep (tm := tm) d.flip c.state ((side c d).reverse.map Lt) []
    (M d.flip :: Lt c.cur :: (side c d.flip).map Lt) (pass_letters _ _)
  have h₃ := hit (tm := tm) d.flip c.state ((side c d).reverse.map Lt).reverse
    (Lt c.cur :: (side c d.flip).map Lt)
  have h₄ := head d.flip hδ ((side c d).reverse.map Lt).reverse ((side c d.flip).map Lt)
  have h₅ := sweep (tm := tm) d.flip s' ((side c d.flip).map Lt)
    (headItems d.flip c.cur b mv ++ ((side c d).reverse.map Lt).reverse) [] (pass_letters _ _)
  simp only [List.append_nil] at h₂ h₅
  have h := (((h₁.trans_leads h₂).trans h₃).trans h₄).trans_leads h₅
  have e : ((side c d).reverse.map Lt).reverse = (side c d.flip.flip).map (Lt (Q := Q)) := by
    simp [Dir.flip_flip, List.map_reverse]
  rw [e] at h
  exact h

/-- The head turns and sweeps over the whole tape, which brings us to `sim_near`. -/
theorem sim_far (c : Cfg Q Γ) (d : Dir) (hv : Valid c) (hne : side c d.flip ≠ [])
    (hs : c.state ≠ tm.halt) :
    ∃ q, Canon (tm.step c) q ∧ LeadsLt tm (Qw d c.state :: enc (stackFar c d), enc []) q := by
  obtain ⟨q, hq, h⟩ := sim_near c d.flip hv hne hs
  refine ⟨q, hq, ?_⟩
  have h₁ := turn (d := d) hs (enc (stackFar c d))
  have h₂ := sweep (tm := tm) d.flip c.state (stackFar c d) [] [] (by
    intro X hX
    simp only [stackFar, List.mem_append, List.mem_cons] at hX
    rcases hX with hX | rfl | rfl | hX
    · exact pass_letters _ _ X hX
    · exact .inr ⟨_, rfl⟩
    · exact .inl (congrArg M (Dir.flip_flip d).symm)
    · exact pass_letters _ _ X hX)
  simp only [List.append_nil, stackFar_reverse] at h₂
  exact (h₁.trans_leads h₂).trans h

/-- One step of the Turing machine, outside the halt state. -/
theorem sim {c : Cfg Q Γ} {q : Query Q Γ} (hv : Valid c) (hq : Canon c q)
    (hs : c.state ≠ tm.halt) : ∃ q', Canon (tm.step c) q' ∧ LeadsLt tm q q' := by
  cases hq with
  | near d hne => exact sim_near c d hv hne hs
  | far d hne => exact sim_far c d hv hne hs

theorem holds_of_halt {c : Cfg Q Γ} {q : Query Q Γ} (hq : Canon c q)
    (hs : c.state = tm.halt) : Holds tm q := by
  cases hq <;> (rw [hs]; exact halt _)

end JavaTS
