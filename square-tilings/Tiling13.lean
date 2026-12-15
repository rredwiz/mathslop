import Std

namespace Tiling13

structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def tiles : List Square :=
  [⟨0,0,13⟩,⟨13,0,8⟩,⟨21,0,7⟩,⟨21,7,1⟩,⟨22,7,6⟩,
   ⟨13,8,4⟩,⟨17,8,5⟩,⟨13,12,3⟩,⟨16,12,1⟩,⟨16,13,12⟩,
   ⟨0,13,11⟩,⟨11,13,2⟩,⟨11,15,5⟩,⟨11,20,5⟩,⟨0,24,10⟩,
   ⟨10,24,1⟩,⟨10,25,9⟩,⟨19,25,9⟩]

def covers (s : Square) (x y : Nat) : Bool :=
  decide (s.x ≤ x ∧ x < s.x+s.side ∧ s.y ≤ y ∧ y < s.y+s.side)

theorem inside : tiles.all (fun s => decide (0 < s.side ∧ s.x+s.side ≤ 28 ∧ s.y+s.side ≤ 34)) = true := by
  decide +kernel

theorem sides : tiles.length = 18 ∧
    ∀ a : Fin 13, (tiles.filter fun s => decide (s.side = a.val + 1)).length =
      (if a.val + 1 = 1 then 3 else if a.val + 1 = 5 then 3 else if a.val + 1 = 9 then 2 else 1) := by
  decide +kernel

theorem everyCellExactlyOnce :
    ∀ x : Fin 28, ∀ y : Fin 34, (tiles.filter fun s => covers s x.val y.val).length = 1 := by
  decide +kernel

#print axioms inside
#print axioms sides
#print axioms everyCellExactlyOnce
end Tiling13
