import Std

namespace Tiling11

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def tiles : List Square :=
  [⟨0,0,11⟩,⟨11,0,8⟩,⟨11,8,3⟩,⟨14,8,5⟩,⟨0,11,7⟩,
   ⟨7,11,6⟩,⟨13,11,1⟩,⟨13,12,1⟩,⟨13,13,4⟩,⟨17,13,2⟩,
   ⟨17,15,2⟩,⟨7,17,1⟩,⟨8,17,1⟩,⟨9,17,10⟩,⟨0,18,9⟩]

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x+s.side ∧ s.y ≤ y ∧ y < s.y+s.side)

theorem inside : tiles.all (fun s => decide (0 < s.side ∧ s.x+s.side ≤ 19 ∧ s.y+s.side ≤ 27)) = true := by
  decide +kernel

theorem sides : tiles.length = 15 ∧
    ∀ a : Fin 11, (tiles.filter fun s => decide (s.side = a.val + 1)).length =
      (if a.val + 1 = 1 then 4 else if a.val + 1 = 2 then 2 else 1) := by
  decide +kernel

theorem everyCellExactlyOnce :
    ∀ x : Fin 19, ∀ y : Fin 27, (tiles.filter fun s => covers s x.val y.val).length = 1 := by
  decide +kernel

#print axioms inside
#print axioms sides
#print axioms everyCellExactlyOnce
end Tiling11
