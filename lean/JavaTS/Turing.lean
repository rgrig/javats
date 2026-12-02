/-
Turing machines, as in §3 of the paper.
-/
namespace JavaTS

/-- A finite type, given by a list of all its elements. -/
class Enumerated (α : Type) where
  elems : List α
  complete : ∀ a, a ∈ elems

inductive Move where
  | L | S | R
  deriving DecidableEq

/-- A side of the tape, or a direction of travel. -/
inductive Dir where
  | L | R
  deriving DecidableEq

namespace Dir

def flip : Dir → Dir
  | L => R
  | R => L

def toMove : Dir → Move
  | L => .L
  | R => .R

end Dir

/-- A Turing machine with states `Q` and alphabet `Γ`; the blank `⊥` is `none`.
The machine reads a symbol or a blank, but always writes a symbol.
The paper also constrains `δ halt`; the reduction does not need that. -/
structure TM (Q Γ : Type) where
  init : Q
  halt : Q
  δ : Q → Option Γ → Q × Γ × Move

/-- The configuration `(q, α, b, γ)`. The left part `α` of the tape is stored reversed,
so that both `left` and `right` begin with the symbol next to the head. -/
structure Cfg (Q Γ : Type) where
  state : Q
  left : List Γ
  cur : Option Γ
  right : List Γ

namespace TM
variable {Q Γ : Type} (tm : TM Q Γ)

/-- One execution step, including the steps that go outside the existing tape. -/
def step (c : Cfg Q Γ) : Cfg Q Γ :=
  match tm.δ c.state c.cur with
  | (q, b, .S) => ⟨q, c.left, some b, c.right⟩
  | (q, b, .L) =>
    match c.left with
    | a :: l => ⟨q, l, some a, b :: c.right⟩
    | [] => ⟨q, [], none, b :: c.right⟩
  | (q, b, .R) =>
    match c.right with
    | a :: r => ⟨q, b :: c.left, some a, r⟩
    | [] => ⟨q, b :: c.left, none, []⟩

/-- The configuration after `n` steps. -/
def run : Nat → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => run n (tm.step c)

/-- The initial configuration `(q_I, ε, ⊥, α_I)`. -/
def start (input : List Γ) : Cfg Q Γ := ⟨tm.init, [], none, input⟩

/-- `tm` halts on `input` if its run reaches the halt state. -/
def Halts (input : List Γ) : Prop :=
  ∃ n, (tm.run n (tm.start input)).state = tm.halt

end TM

end JavaTS
