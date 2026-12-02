import JavaTS.Sweep.Table

/-
Steps of the subtyping machine of the Fig. 4 class table, and moves of its head over the tape.
-/
namespace JavaTS.Sweep

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ]

abbrev Holds (tm : TM Q Γ) (p : Query (Cls Q Γ)) : Prop := (table tm).Holds (.app Z []) p

abbrev Leads (tm : TM Q Γ) (p q : Query (Cls Q Γ)) : Prop := (table tm).Leads (.app Z []) p q

abbrev LeadsLt (tm : TM Q Γ) (p q : Query (Cls Q Γ)) : Prop :=
  (table tm).LeadsLt (.app Z []) p q

variable {tm : TM Q Γ} {d : Dir} {s s' : Q} {a : Option Γ} {b : Γ} {mv : Move}

/-! ### Steps of the subtyping machine -/

/-- The pattern (4) of the paper: a step by a rule `c x ⊑ X N w x`,
followed by a step that cancels the two `N`. -/
theorem step₂ {c X : Cls Q Γ} {w : List (Cls Q Γ)}
    (h : ∀ t t', Star (table tm).Inh (.app c [t]) (.app X [t']) ↔ t' = wd (N :: w) t)
    (u v : List (Cls Q Γ)) : LeadsLt tm (c :: u, X :: N :: v) (w ++ u, v) :=
  (step h u (N :: v)).trans (step (fun _ _ => star_N) v (w ++ u))

/-- At the end of the tape, the head turns around. -/
theorem turn (hs : s ≠ tm.halt) (u : List (Cls Q Γ)) :
    LeadsLt tm (Qw d s :: u, enc []) (Qw d.flip s :: enc [], u) :=
  ((step (fun _ _ => star_turn₁ hs) u [E]).trans
    (step (fun _ _ => star_turn₂) [] (N :: u))).trans
    (step (fun _ _ => star_N) u (Qw d.flip s :: enc []))

/-- At the end of the tape, in the halt state, the subtyping machine halts. -/
theorem halt (u : List (Cls Q Γ)) : Holds tm (Qw d tm.halt :: u, enc []) := by
  have hZ : (table tm).Sub (.app Z []) (.app Z []) := .rule .refl rfl (by simp)
  have hE : (table tm).Sub (.app E [.app Z []]) (.app E [.app Z []]) :=
    .rule .refl rfl (by simpa using hZ)
  exact .rule star_halt rfl (by simpa using hE)

/-! ### Moves of the head over the tape -/

/-- What `Q_s^{wd}` passes over: letters, and the marker that points backwards. -/
def Pass (d : Dir) (X : Cls Q Γ) : Prop := X = M d.flip ∨ ∃ a, X = Lt a

theorem pass {X : Cls Q Γ} (h : Pass d X) (s : Q) (u v : List (Cls Q Γ)) :
    LeadsLt tm (Qw d s :: enc u, enc (X :: v)) (Qw d s :: enc (X :: u), enc v) := by
  rcases h with rfl | ⟨a, rfl⟩
  · exact step₂ (fun _ _ => star_pass_M) _ _
  · exact step₂ (fun _ _ => star_pass_Lt) _ _

theorem sweep (d : Dir) (s : Q) : ∀ xs u v : List (Cls Q Γ), (∀ X ∈ xs, Pass d X) →
    Leads tm (Qw d s :: enc u, enc (xs ++ v)) (Qw d s :: enc (xs.reverse ++ u), enc v)
  | [], _, _, _ => Leads.refl _
  | X :: xs, u, v, h => by
    have h₁ := (pass (tm := tm) (h X List.mem_cons_self) s u (xs ++ v)).leads
    have h₂ := sweep d s xs (X :: u) v fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    have e : (X :: xs).reverse ++ u = xs.reverse ++ X :: u := by simp
    rw [e]
    exact h₁.trans h₂

/-- The marker that points forwards announces the cell under the Turing machine head. -/
theorem hit (d : Dir) (s : Q) (u v : List (Cls Q Γ)) :
    LeadsLt tm (Qw d s :: enc u, enc (M d :: v)) (Qh d s :: enc u, enc v) :=
  step₂ (fun _ _ => star_hit) _ _

/-- One step of the Turing machine. -/
theorem head (d : Dir) (hδ : tm.δ s a = (s', b, mv)) (u v : List (Cls Q Γ)) :
    LeadsLt tm (Qh d s :: enc u, enc (Lt a :: v))
      (Qw d s' :: enc (headItems d a b mv ++ u), enc v) := by
  rw [← pad_enc]
  exact step₂ (fun _ _ => star_head hδ) _ _

end JavaTS.Sweep
