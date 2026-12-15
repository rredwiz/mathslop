import Std

namespace Tiling10

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def tiles : List Square :=
  [⟨0,0,10⟩,⟨10,0,5⟩,⟨10,5,5⟩,⟨0,10,9⟩,⟨9,10,6⟩,⟨9,16,6⟩,
   ⟨0,19,4⟩,⟨4,19,2⟩,⟨6,19,3⟩,⟨4,21,2⟩,⟨6,22,1⟩,⟨7,22,8⟩,⟨0,23,7⟩]

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x+s.side ∧ s.y ≤ y ∧ y < s.y+s.side)

theorem inside : tiles.all (fun s => decide (0 < s.side ∧ s.x+s.side ≤ 15 ∧ s.y+s.side ≤ 30)) = true := by
  decide +kernel

theorem sides : tiles.length = 13 ∧
    ∀ a : Fin 10, (tiles.filter fun s => decide (s.side = a.val + 1)).length =
      (if a.val + 1 = 2 ∨ a.val + 1 = 5 ∨ a.val + 1 = 6 then 2 else 1) := by
  decide +kernel

theorem everyCellExactlyOnce :
    ∀ x : Fin 15, ∀ y : Fin 30, (tiles.filter fun s => covers s x.val y.val).length = 1 := by
  decide +kernel

#print axioms inside
#print axioms sides
#print axioms everyCellExactlyOnce
end Tiling10
