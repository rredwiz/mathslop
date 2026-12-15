import Std

/-!
Integer-coordinate formulation of OEIS A365236.
A square (x,y,s) occupies the half-open box [x,x+s) × [y,y+s).
Testing all unit cells suffices for these integral coordinates.
The explicit examples are valid also in the unrestricted geometric problem.
This file defines the problem. Witnesses.lean contains the constructions;
Exact.lean proves optimality for n=10.
-/
namespace A365236

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x + s.side ∧ s.y ≤ y ∧ y < s.y + s.side)

def Feasible (n extras : Nat) : Prop :=
  ∃ (width height : Nat) (tiles : List Square),
    0 < width ∧ 0 < height ∧ tiles.length = n + extras ∧
    (∀ a : Fin n, tiles.any (fun s => decide (s.side = a.val + 1)) = true) ∧
    tiles.all (fun s => decide (0 < s.side ∧ s.x + s.side ≤ width ∧
                               s.y + s.side ≤ height)) = true ∧
    ∀ x : Fin width, ∀ y : Fin height,
      (tiles.filter fun s => covers s x.val y.val).length = 1

def IsMinimum (n k : Nat) : Prop :=
  Feasible n k ∧ ∀ j, Feasible n j → k ≤ j

end A365236

