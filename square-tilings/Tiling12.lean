import Std

namespace Tiling12

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def tiles : List Square :=
  [⟨0,0,12⟩,⟨12,0,9⟩,⟨12,9,9⟩,⟨0,12,8⟩,⟨8,12,4⟩,
   ⟨8,16,4⟩,⟨12,18,2⟩,⟨14,18,7⟩,⟨0,20,6⟩,⟨6,20,3⟩,
   ⟨9,20,5⟩,⟨6,23,3⟩,⟨9,25,1⟩,⟨10,25,11⟩,⟨0,26,10⟩]

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x+s.side ∧ s.y ≤ y ∧ y < s.y+s.side)

theorem inside : tiles.all (fun s => decide (0 < s.side ∧ s.x+s.side ≤ 21 ∧ s.y+s.side ≤ 36)) = true := by
  decide +kernel

theorem sides : tiles.length = 15 ∧
    ∀ a : Fin 12, (tiles.filter fun s => decide (s.side = a.val + 1)).length =
      (if a.val + 1 = 3 ∨ a.val + 1 = 4 ∨ a.val + 1 = 9 then 2 else 1) := by
  decide +kernel

theorem everyCellExactlyOnce :
    ∀ x : Fin 21, ∀ y : Fin 36, (tiles.filter fun s => covers s x.val y.val).length = 1 := by
  decide +kernel

#print axioms inside
#print axioms sides
#print axioms everyCellExactlyOnce
end Tiling12
