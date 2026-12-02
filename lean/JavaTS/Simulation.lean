import JavaTS.Table

/-
The subtyping machine of the Fig. 4 class table simulates the Turing machine.

A subtyping query between unary types has at most one derivation, a chain.
So we follow the chain: `LeadsLt p q` says that deriving `p` amounts to deriving `q`,
which is strictly lower in the chain.
-/
namespace JavaTS

open Cls ClassTable

variable {Q Γ : Type} [DecidableEq Q] [Enumerated Q] [Enumerated Γ]

/-- `(u, v)` stands for the query `word u <: word v`. -/
abbrev Query (Q Γ : Type) := List (Cls Q Γ) × List (Cls Q Γ)

section Leads
variable (tm : TM Q Γ)

def Holds (p : Query Q Γ) : Prop := (table tm).Sub (word p.1) (word p.2)

def HoldsN (n : Nat) (p : Query Q Γ) : Prop := (table tm).SubN n (word p.1) (word p.2)

/-- `q` implies `p`, and a derivation of `p` contains a derivation of `q`. -/
structure Leads (p q : Query Q Γ) : Prop where
  back : Holds tm q → Holds tm p
  fwd : ∀ n, HoldsN tm n p → ∃ m, m ≤ n ∧ HoldsN tm m q

/-- As `Leads`, but the derivation of `q` is strictly smaller. -/
structure LeadsLt (p q : Query Q Γ) : Prop where
  back : Holds tm q → Holds tm p
  fwd : ∀ n, HoldsN tm n p → ∃ m, m < n ∧ HoldsN tm m q

variable {tm} {p q r : Query Q Γ}

theorem Leads.refl (p : Query Q Γ) : Leads tm p p :=
  ⟨id, fun n h => ⟨n, Nat.le_refl n, h⟩⟩

theorem Leads.trans (h₁ : Leads tm p q) (h₂ : Leads tm q r) : Leads tm p r :=
  ⟨h₁.back ∘ h₂.back, fun n h =>
    let ⟨m, hm, h⟩ := h₁.fwd n h
    let ⟨k, hk, h⟩ := h₂.fwd m h
    ⟨k, Nat.le_trans hk hm, h⟩⟩

theorem LeadsLt.trans_leads (h₁ : LeadsLt tm p q) (h₂ : Leads tm q r) : LeadsLt tm p r :=
  ⟨h₁.back ∘ h₂.back, fun n h =>
    let ⟨m, hm, h⟩ := h₁.fwd n h
    let ⟨k, hk, h⟩ := h₂.fwd m h
    ⟨k, Nat.lt_of_le_of_lt hk hm, h⟩⟩

theorem LeadsLt.leads (h : LeadsLt tm p q) : Leads tm p q :=
  ⟨h.back, fun n hn => let ⟨m, hm, h⟩ := h.fwd n hn; ⟨m, Nat.le_of_lt hm, h⟩⟩

theorem LeadsLt.trans (h₁ : LeadsLt tm p q) (h₂ : LeadsLt tm q r) : LeadsLt tm p r :=
  h₁.trans_leads h₂.leads

end Leads

variable {tm : TM Q Γ} {d : Dir} {s s' : Q} {a : Option Γ} {b : Γ} {mv : Move}

/-! ### Steps of the subtyping machine -/

/-- One step: if `c x ⊑* e t` only for `t = w x`, then `c u <: e v` amounts to `v <: w u`. -/
theorem step {c e : Cls Q Γ} {w : List (Cls Q Γ)}
    (h : ∀ t t', Star (table tm).Inh (.app c [t]) (.app e [t']) ↔ t' = wd w t)
    (u v : List (Cls Q Γ)) : LeadsLt tm (c :: u, e :: v) (v, w ++ u) := by
  have key : ∀ n, HoldsN tm (n + 1) (c :: u, e :: v) ↔ HoldsN tm n (v, w ++ u) := fun n => by
    simp only [HoldsN, word_cons, ← wd_word]
    exact subN_unary fun t' => h _ t'
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := Sub.subN hq
    exact ((key n).2 hn).sub
  · intro n hn
    cases n with
    | zero => exact absurd hn not_subN_zero
    | succ n => exact ⟨n, Nat.lt_succ_self n, (key n).1 hn⟩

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
  exact .rule star_halt rfl (by simpa [word] using hE)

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

end JavaTS
