import Std

namespace Tiling14

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def tiles : List Square :=
  [⟨0,0,14⟩,⟨14,0,11⟩,⟨14,11,3⟩,⟨17,11,8⟩,⟨0,14,12⟩,
   ⟨12,14,5⟩,⟨12,19,13⟩,⟨0,26,12⟩,⟨12,32,7⟩,⟨19,32,6⟩,
   ⟨19,38,6⟩,⟨0,38,10⟩,⟨10,38,1⟩,⟨11,38,1⟩,⟨10,39,9⟩,
   ⟨19,44,4⟩,⟨23,44,2⟩,⟨23,46,2⟩]

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x+s.side ∧ s.y ≤ y ∧ y < s.y+s.side)

theorem inside : tiles.all (fun s => decide (0 < s.side ∧ s.x+s.side ≤ 25 ∧ s.y+s.side ≤ 48)) = true := by
  decide +kernel

theorem sides : tiles.length = 18 ∧
    ∀ a : Fin 14, (tiles.filter fun s => decide (s.side = a.val + 1)).length =
      (if a.val + 1 = 1 then 2 else if a.val + 1 = 2 then 2 else if a.val + 1 = 6 then 2 else if a.val + 1 = 12 then 2 else 1) := by
  decide +kernel

theorem everyCellExactlyOnce :
    ∀ x : Fin 25, ∀ y : Fin 48, (tiles.filter fun s => covers s x.val y.val).length = 1 := by
  decide +kernel

#print axioms inside
#print axioms sides
#print axioms everyCellExactlyOnce
end Tiling14
