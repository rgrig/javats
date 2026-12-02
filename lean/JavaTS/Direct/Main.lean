import JavaTS.Direct.Table

/-
The subtyping machine of the direct reduction simulates the Turing machine,
with two or three steps for each step of the Turing machine.
-/
namespace JavaTS.Direct

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ]

abbrev Holds (tm : TM Q Γ) (p : Query (Cls Q Γ)) : Prop := (table tm).Holds (.app Z []) p

abbrev LeadsLt (tm : TM Q Γ) (p q : Query (Cls Q Γ)) : Prop :=
  (table tm).LeadsLt (.app Z []) p q

variable {tm : TM Q Γ} {d : Dir} {s s' : Q} {a : Option Γ} {b : Γ}
  {X : Cls Q Γ} {r : List (Cls Q Γ)}

/-! ### Steps of the subtyping machine -/

/-- One step, by the rule `c x ⊑ e w x`. -/
theorem step {c e : Cls Q Γ} {w : List (Cls Q Γ)} (h : sup? tm c e = some (wd w (.var 0)))
    (u v : List (Cls Q Γ)) : LeadsLt tm (c :: u, e :: v) (v, w ++ u) :=
  ClassTable.step (fun _ _ => by simp [star_sup? h]) u v

/-- The padding `X` that follows the scanned cell, and what `X` must put back:
nothing in the middle of the tape, and the end of the tape after `L_#`. -/
inductive Pad : Cls Q Γ → List (Cls Q Γ) → Prop
  | mid : Pad P []
  | last : Pad E [Lt none, E]

/-- The Turing machine head moves to the side where the scanned cell is kept. -/
theorem go (hX : Pad X r) (hs : s ≠ tm.halt) (hδ : tm.δ s a = (s', b, d.toMove))
    (u v : List (Cls Q Γ)) :
    LeadsLt tm (St d s :: u, Lt a :: X :: v) (St d s' :: Lt (some b) :: P :: u, r ++ v) := by
  have h₁ : sup? tm (St d s) (Lt a) = some (wd [C, St d s', Lt (some b), P] (.var 0)) := by
    simp [sup?, hs, hδ]
  have h₂ : sup? tm X C = some (wd r (.var 0)) := by cases hX <;> rfl
  exact (step h₁ u (X :: v)).trans (step h₂ v _)

/-- The Turing machine head moves to the other side: the subtyping machine turns around. -/
theorem turn (hX : Pad X r) (hs : s ≠ tm.halt) (hδ : tm.δ s a = (s', b, d.flip.toMove))
    (u v : List (Cls Q Γ)) :
    LeadsLt tm (St d s :: u, Lt a :: X :: v)
      (St d.flip s' :: Lt (some b) :: P :: (r ++ v), u) := by
  have h₁ : sup? tm (St d s) (Lt a) = some (wd [T d.flip s' b, N] (.var 0)) := by
    cases d <;> simp [sup?, hs, hδ, Dir.flip, Dir.toMove]
  have h₂ : sup? tm X (T d.flip s' b)
      = some (wd (N :: St d.flip s' :: Lt (some b) :: P :: r) (.var 0)) := by
    cases hX <;> rfl
  exact ((step h₁ u (X :: v)).trans (step h₂ v (N :: u))).trans
    (ClassTable.step (fun _ _ => star_N) u _)

/-- The Turing machine head stays: the subtyping machine turns around,
and leaves the new symbol on the other side. -/
theorem stay (hX : Pad X r) (hs : s ≠ tm.halt) (hδ : tm.δ s a = (s', b, .S))
    (u v : List (Cls Q Γ)) :
    LeadsLt tm (St d s :: u, Lt a :: X :: v)
      (St d.flip s' :: (r ++ v), Lt (some b) :: P :: u) := by
  have h₁ : sup? tm (St d s) (Lt a)
      = some (wd [S d.flip s', N, Lt (some b), P] (.var 0)) := by
    cases d <;> simp [sup?, hs, hδ, Dir.toMove]
  have h₂ : sup? tm X (S d.flip s') = some (wd (N :: St d.flip s' :: r) (.var 0)) := by
    cases hX <;> rfl
  exact ((step h₁ u (X :: v)).trans (step h₂ v (N :: Lt (some b) :: P :: u))).trans
    (ClassTable.step (fun _ _ => star_N) _ _)

/-- In the halt state, the subtyping machine discards both sides of the tape. -/
theorem halt (hX : Pad X r) (u v : List (Cls Q Γ)) :
    Holds tm (St d tm.halt :: u, Lt a :: X :: v) := by
  have hZ : (table tm).Sub (.app Z []) (.app Z []) := .rule .refl rfl (by simp)
  have h₁ : sup? tm (St d tm.halt) (Lt a) = some (wd [A] (.app Z [])) := by simp [sup?]
  have h₂ : sup? tm X A = some (.app Z []) := by cases hX <;> rfl
  have hA : (table tm).Sub (.app X [wd v (.app Z [])]) (.app A [.app Z []]) :=
    .rule (ts' := [.app Z []]) ((star_sup? h₂).2 (by simp)) rfl (by simpa using hZ)
  show (table tm).Sub (.app (St d tm.halt) [wd u (.app Z [])])
    (.app (Lt a) [.app X [wd v (.app Z [])]])
  exact .rule (ts' := [.app A [.app Z []]]) ((star_sup? h₁).2 (by simp)) rfl (by simpa using hA)

/-! ### The invariant -/

variable {c : Cfg Q Γ}

/-- The part of the tape on one side of the head, the nearest cell first. -/
def part (c : Cfg Q Γ) : Dir → List Γ
  | .L => c.left
  | .R => c.right

def scan : Option Γ → List (Cls Q Γ)
  | none => []
  | some a => [Lt (some a), P]

/-- The query that represents the configuration `c` when the scanned cell is kept
on the `d` side: `Q_s^d` on top of the other side is a subtype of the `d` side. -/
def query (c : Cfg Q Γ) (d : Dir) : Query (Cls Q Γ) :=
  (St d c.state :: enc (part c d.flip), scan c.cur ++ enc (part c d))

/-- A scanned blank is represented by the end marker of the `d` side. -/
def Ok (c : Cfg Q Γ) (d : Dir) : Prop := c.cur = none → part c d = []

omit [DecidableEq Q] [Enumerated Q] [Enumerated Γ] in
theorem passive (hok : Ok c d) :
    ∃ X r v, Pad (Q := Q) X r ∧ scan c.cur ++ enc (part c d) = Lt c.cur :: X :: v ∧
      r ++ v = enc (part c d) := by
  cases hc : c.cur with
  | none => rw [hok hc]; exact ⟨E, _, [], .last, rfl, rfl⟩
  | some a => exact ⟨P, _, _, .mid, rfl, rfl⟩

omit [DecidableEq Q] [Enumerated Q] [Enumerated Γ] in
theorem step_go (hδ : tm.δ c.state c.cur = (s', b, d.toMove)) :
    query (tm.step c) d = (St d s' :: Lt (some b) :: P :: enc (part c d.flip), enc (part c d)) ∧
      Ok (tm.step c) d := by
  obtain ⟨s, l, cur, r⟩ := c
  cases d <;> cases l <;> cases r <;>
    simp_all [TM.step, query, part, scan, enc, Ok, Dir.flip, Dir.toMove]

omit [DecidableEq Q] [Enumerated Q] [Enumerated Γ] in
theorem step_turn (hδ : tm.δ c.state c.cur = (s', b, d.flip.toMove)) :
    query (tm.step c) d.flip
        = (St d.flip s' :: Lt (some b) :: P :: enc (part c d), enc (part c d.flip)) ∧
      Ok (tm.step c) d.flip := by
  obtain ⟨s, l, cur, r⟩ := c
  cases d <;> cases l <;> cases r <;>
    simp_all [TM.step, query, part, scan, enc, Ok, Dir.flip, Dir.toMove]

omit [DecidableEq Q] [Enumerated Q] [Enumerated Γ] in
theorem step_stay (hδ : tm.δ c.state c.cur = (s', b, .S)) :
    query (tm.step c) d.flip
        = (St d.flip s' :: enc (part c d), Lt (some b) :: P :: enc (part c d.flip)) ∧
      Ok (tm.step c) d.flip := by
  obtain ⟨s, l, cur, r⟩ := c
  cases d <;> simp_all [TM.step, query, part, scan, Ok, Dir.flip]

/-- One step of the Turing machine, outside the halt state. -/
theorem sim (c : Cfg Q Γ) (d : Dir) (hok : Ok c d) (hs : c.state ≠ tm.halt) :
    ∃ d', Ok (tm.step c) d' ∧ LeadsLt tm (query c d) (query (tm.step c) d') := by
  obtain ⟨X, r, v, hX, hp, hrv⟩ := passive hok
  rcases hδ : tm.δ c.state c.cur with ⟨s', b, mv⟩
  have hq : query c d = (St d c.state :: enc (part c d.flip), Lt c.cur :: X :: v) := by
    rw [query, hp]
  rw [hq]
  by_cases h₁ : mv = d.toMove
  · subst h₁
    obtain ⟨e, hok'⟩ := step_go hδ
    refine ⟨d, hok', ?_⟩
    rw [e, ← hrv]
    exact go hX hs hδ _ _
  · by_cases h₂ : mv = .S
    · subst h₂
      obtain ⟨e, hok'⟩ := step_stay (d := d) hδ
      refine ⟨d.flip, hok', ?_⟩
      rw [e, ← hrv]
      exact stay hX hs hδ _ _
    · have h₃ : mv = d.flip.toMove := by
        cases mv <;> cases d <;> simp_all [Dir.flip, Dir.toMove]
      subst h₃
      obtain ⟨e, hok'⟩ := step_turn hδ
      refine ⟨d.flip, hok', ?_⟩
      rw [e, ← hrv]
      exact turn hX hs hδ _ _

theorem holds_of_halt (hok : Ok c d) (hs : c.state = tm.halt) : Holds tm (query c d) := by
  obtain ⟨X, r, v, hX, hp, -⟩ := passive hok
  rw [query, hp, hs]
  exact halt hX _ _

/-- **Theorem 1**, by the direct reduction. The Turing machine `tm` halts on `input`
if and only if `subtype tm input <: supertype` according to the class table `table tm`. -/
theorem main (tm : TM Q Γ) (input : List Γ) :
    tm.Halts input ↔ (table tm).Sub (subtype tm input) supertype :=
  halts_iff_holds (Inv := fun c q => ∃ d, Ok c d ∧ q = query c d)
    (c := tm.start input) (q := query (tm.start input) .L)
    (fun _ _ ⟨_, hok, hq⟩ hs => hq ▸ holds_of_halt hok hs)
    (fun c _ ⟨d, hok, hq⟩ hs =>
      let ⟨d', hok', hl⟩ := sim c d hok hs
      ⟨_, ⟨d', hok', rfl⟩, hq ▸ hl⟩)
    ⟨.L, fun _ => rfl, rfl⟩

end JavaTS.Direct
