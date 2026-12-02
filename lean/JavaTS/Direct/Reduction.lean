import JavaTS.Unary
import JavaTS.Turing

/-
A second reduction from Turing machines to subtyping queries.
The head of the subtyping machine stays next to the head of the Turing machine,
and turns around wherever it needs to; see `direct.tex`.
-/
namespace JavaTS.Direct

/-- The classes. `Z` has arity 0, all others have arity 1. -/
inductive Cls (Q Γ : Type) where
  | Z | N
  /-- padding: follows each cell `L_a` -/
  | P
  /-- padding: follows the end marker `L_#` -/
  | E
  /-- signal: accept -/
  | A
  /-- signal: the head keeps going -/
  | C
  /-- `L_a`; `Lt none` is `L_#` -/
  | Lt (a : Option Γ)
  /-- `Q_s^d`: state `s`, the scanned cell is on the `d` side of the tape -/
  | St (d : Dir) (s : Q)
  /-- `T_{s,b}^d`, signal: turn, write `b`, continue with `Q_s^d` -/
  | T (d : Dir) (s : Q) (b : Γ)
  /-- `S_s^d`, signal: turn, continue with `Q_s^d` -/
  | S (d : Dir) (s : Q)

open Cls

section
variable {Q Γ : Type}

/-- `word [C₁, …, Cₙ]` is the type `C₁ C₂ … Cₙ Z`. -/
def word (w : List (Cls Q Γ)) : Ty (Cls Q Γ) := wd w (.app Z [])

/-- One side of the tape, starting with the cell nearest the head:
`L_{a₁} P L_{a₂} P … L_{aₙ} P L_# E`. -/
def enc : List Γ → List (Cls Q Γ)
  | [] => [Lt none, E]
  | a :: as => Lt (some a) :: P :: enc as

variable [DecidableEq Q]

/-- The class table, as a partial function:
`sup? tm C D = some t` when `C x ⊑ D t` is an inheritance rule. -/
def sup? (tm : TM Q Γ) : Cls Q Γ → Cls Q Γ → Option (Ty (Cls Q Γ))
  | St d s, Lt a =>
    if s = tm.halt then some (wd [A] (.app Z []))
    else
      let (s', b, mv) := tm.δ s a
      some (
        if mv = d.toMove then wd [C, St d s', Lt (some b), P] (.var 0)
        else if mv = .S then wd [S d.flip s', N, Lt (some b), P] (.var 0)
        else wd [T d.flip s' b, N] (.var 0))
  | P, C => some (.var 0)
  | P, T d s b => some (wd [N, St d s, Lt (some b), P] (.var 0))
  | P, S d s => some (wd [N, St d s] (.var 0))
  | P, A => some (.app Z [])
  | E, C => some (wd [Lt none, E] (.var 0))
  | E, T d s b => some (wd [N, St d s, Lt (some b), P, Lt none, E] (.var 0))
  | E, S d s => some (wd [N, St d s, Lt none, E] (.var 0))
  | E, A => some (.app Z [])
  | _, _ => none

variable [Enumerated Q] [Enumerated Γ]

def classes : List (Cls Q Γ) :=
  [Z, N, P, E, A, C, Lt none]
    ++ (Enumerated.elems (α := Γ)).map (fun a => Lt (some a))
    ++ (Enumerated.elems (α := Q)).flatMap (fun s =>
        [St .L s, St .R s, S .L s, S .R s]
          ++ (Enumerated.elems (α := Γ)).flatMap (fun b => [T .L s b, T .R s b]))

def arity : Cls Q Γ → Nat
  | Z => 0
  | _ => 1

/-- The class table that simulates `tm`. -/
def table (tm : TM Q Γ) : ClassTable (Cls Q Γ) := .ofFun arity classes (sup? tm)

/-- `Q_I^L L_{a₁} P … L_{aₘ} P L_# E Z`, for the input `a₁ … aₘ`. -/
def subtype (tm : TM Q Γ) (input : List Γ) : Ty (Cls Q Γ) :=
  word (St .L tm.init :: enc input)

/-- `L_# E Z` -/
def supertype : Ty (Cls Q Γ) := word (enc [])

end

end JavaTS.Direct
