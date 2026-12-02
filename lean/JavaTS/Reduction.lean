import JavaTS.Subtyping
import JavaTS.Turing

/-
The reduction of §5: from a Turing machine and an input tape
to a class table and a subtyping query.
-/
namespace JavaTS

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

/-- The classes of §5. `Z` has arity 0, all others have arity 1. -/
inductive Cls (Q Γ : Type) where
  | Z | N | E
  /-- `M^L`, `M^R` -/
  | M (d : Dir)
  /-- `L_a`; `Lt none` is `L_#` -/
  | Lt (a : Option Γ)
  /-- `Q_s^{wL}`, `Q_s^{wR}` -/
  | Qw (d : Dir) (s : Q)
  /-- `Q_s^L`, `Q_s^R` -/
  | Qh (d : Dir) (s : Q)
  /-- `Q_s^{LR}` for `d = L`, `Q_s^{RL}` for `d = R` -/
  | Qt (d : Dir) (s : Q)

open Cls

section
variable {Q Γ : Type}

/-- `wd [C₁, …, Cₙ] t` is the type `C₁ (C₂ (… (Cₙ t)))`. -/
def wd (w : List (Cls Q Γ)) (t : Ty (Cls Q Γ)) : Ty (Cls Q Γ) :=
  w.foldr (fun c t => .app c [t]) t

/-- `word [C₁, …, Cₙ]` is the type `C₁ C₂ … Cₙ Z`. -/
def word (w : List (Cls Q Γ)) : Ty (Cls Q Γ) := wd w (.app Z [])

/-- Follow each class by `N`. -/
def pad : List (Cls Q Γ) → List (Cls Q Γ)
  | [] => []
  | X :: xs => X :: N :: pad xs

/-- One side of the tape of the subtyping machine: `X₁ N X₂ N … Xₙ N E E`. -/
def enc (xs : List (Cls Q Γ)) : List (Cls Q Γ) := pad xs ++ [E, E]

/-- What `Q_s^d` leaves behind when it replaces the scanned symbol `a` by `b` and the
Turing machine head moves as `mv`: the new symbol and a marker for the new head position.
When `a` is the end marker `#`, the tape also grows by one cell. -/
def headItems (d : Dir) (a : Option Γ) (b : Γ) (mv : Move) : List (Cls Q Γ) :=
  (match a with
    | none => [Lt none]
    | some _ => []) ++
  if mv = .S then [M d.flip, Lt (some b)]
  else if mv = d.toMove then [M d, Lt (some b)]
  else [Lt (some b), M d.flip]

variable [DecidableEq Q]

/-- The class table of Fig. 4, as a partial function:
`sup? tm C D = some t` when `C x ⊑ D t` is an inheritance rule.
The direction `d` ranges over `L` and `R`; the figure shows the rules for `d = L`. -/
def sup? (tm : TM Q Γ) : Cls Q Γ → Cls Q Γ → Option (Ty (Cls Q Γ))
  | Qw d s, M d' =>
    some (if d' = d then wd [N, Qh d s] (.var 0) else wd [N, Qw d s, M d', N] (.var 0))
  | Qw d s, Lt a => some (wd [N, Qw d s, Lt a, N] (.var 0))
  | Qw d s, E =>
    some (if s = tm.halt then wd [E] (.app Z []) else wd [Qt d s, N] (.var 0))
  | E, Qt d s => some (wd [N, Qw d.flip s, E, E] (.var 0))
  | Qh d s, Lt a =>
    let (s', b, mv) := tm.δ s a
    some (wd (N :: Qw d s' :: pad (headItems d a b mv)) (.var 0))
  | _, _ => none

variable [Enumerated Q] [Enumerated Γ]

def classes : List (Cls Q Γ) :=
  [Z, N, E, M .L, M .R, Lt none]
    ++ (Enumerated.elems (α := Γ)).map (fun a => Lt (some a))
    ++ (Enumerated.elems (α := Q)).flatMap
        (fun s => [Qw .L s, Qw .R s, Qh .L s, Qh .R s, Qt .L s, Qt .R s])

/-- The class table that simulates `tm`. -/
def table (tm : TM Q Γ) : ClassTable (Cls Q Γ) where
  arity
    | Z => 0
    | _ => 1
  rules := classes.flatMap fun c => classes.filterMap fun d =>
    (sup? tm c d).map fun t => ⟨c, d, [t]⟩

/-- `Q_I^{wR} L_# N L_{aₘ} N … L_{a₁} N M^L N L_# N E E Z`, for the input `a₁ … aₘ`. -/
def subtype (tm : TM Q Γ) (input : List Γ) : Ty (Cls Q Γ) :=
  word (Qw .R tm.init ::
    enc (Lt none :: input.reverse.map (fun a => Lt (some a)) ++ [M .L, Lt none]))

/-- `E E Z` -/
def supertype : Ty (Cls Q Γ) := word (enc [])

end

end JavaTS
