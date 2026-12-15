import Std

/-!
Integer-coordinate formulation of OEIS A365236.
A square (x,y,s) occupies the half-open box [x,x+s) × [y,y+s).
Testing all unit cells suffices for these integral coordinates.
The explicit examples are valid also in the unrestricted geometric problem.
This file proves feasibility and refutes the proposed minimum 5 at n=10.
It does NOT formalize the exhaustive lower bounds.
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

def witness1 : List Square :=
  [⟨0,0,1⟩]

theorem upper1 : Feasible 1 0 := by
  refine ⟨1, 1, witness1, ?_⟩
  decide +kernel

#print axioms upper1

def witness2 : List Square :=
  [⟨0,0,2⟩,⟨0,2,1⟩,⟨1,2,1⟩]

theorem upper2 : Feasible 2 1 := by
  refine ⟨2, 3, witness2, ?_⟩
  decide +kernel

#print axioms upper2

def witness3 : List Square :=
  [⟨0,0,3⟩,⟨0,3,2⟩,⟨2,3,1⟩,⟨2,4,1⟩]

theorem upper3 : Feasible 3 1 := by
  refine ⟨3, 5, witness3, ?_⟩
  decide +kernel

#print axioms upper3

def witness4 : List Square :=
  [⟨0,0,4⟩,⟨4,0,3⟩,⟨4,3,3⟩,⟨0,4,4⟩,⟨4,6,2⟩,
   ⟨6,6,1⟩,⟨6,7,1⟩]

theorem upper4 : Feasible 4 3 := by
  refine ⟨7, 8, witness4, ?_⟩
  decide +kernel

#print axioms upper4

def witness5 : List Square :=
  [⟨0,0,5⟩,⟨5,0,3⟩,⟨5,3,2⟩,⟨7,3,1⟩,⟨7,4,1⟩,
   ⟨0,5,4⟩,⟨4,5,4⟩]

theorem upper5 : Feasible 5 2 := by
  refine ⟨8, 9, witness5, ?_⟩
  decide +kernel

#print axioms upper5

def witness6 : List Square :=
  [⟨0,0,6⟩,⟨6,0,3⟩,⟨6,3,3⟩,⟨0,6,5⟩,⟨5,6,4⟩,
   ⟨5,10,4⟩,⟨0,11,3⟩,⟨3,11,2⟩,⟨3,13,1⟩,⟨4,13,1⟩]

theorem upper6 : Feasible 6 4 := by
  refine ⟨9, 14, witness6, ?_⟩
  decide +kernel

#print axioms upper6

def witness7 : List Square :=
  [⟨0,0,7⟩,⟨7,0,6⟩,⟨7,6,6⟩,⟨0,7,4⟩,⟨4,7,3⟩,
   ⟨4,10,1⟩,⟨5,10,2⟩,⟨0,11,5⟩,⟨5,12,4⟩,⟨9,12,4⟩]

theorem upper7 : Feasible 7 3 := by
  refine ⟨13, 16, witness7, ?_⟩
  decide +kernel

#print axioms upper7

def witness8 : List Square :=
  [⟨0,0,8⟩,⟨8,0,6⟩,⟨8,6,1⟩,⟨9,6,5⟩,⟨8,7,1⟩,
   ⟨0,8,7⟩,⟨7,8,2⟩,⟨7,10,2⟩,⟨9,11,1⟩,⟨10,11,4⟩,
   ⟨7,12,3⟩]

theorem upper8 : Feasible 8 3 := by
  refine ⟨14, 15, witness8, ?_⟩
  decide +kernel

#print axioms upper8

def witness9 : List Square :=
  [⟨0,0,9⟩,⟨9,0,6⟩,⟨9,6,4⟩,⟨13,6,2⟩,⟨13,8,2⟩,
   ⟨0,9,5⟩,⟨5,9,4⟩,⟨9,10,3⟩,⟨12,10,3⟩,⟨5,13,1⟩,
   ⟨6,13,1⟩,⟨7,13,8⟩,⟨0,14,7⟩]

theorem upper9 : Feasible 9 4 := by
  refine ⟨15, 21, witness9, ?_⟩
  decide +kernel

#print axioms upper9

def witness10 : List Square :=
  [⟨0,0,10⟩,⟨10,0,5⟩,⟨10,5,5⟩,⟨0,10,9⟩,⟨9,10,6⟩,
   ⟨9,16,6⟩,⟨0,19,4⟩,⟨4,19,2⟩,⟨6,19,3⟩,⟨4,21,2⟩,
   ⟨6,22,1⟩,⟨7,22,8⟩,⟨0,23,7⟩]

theorem upper10 : Feasible 10 3 := by
  refine ⟨15, 30, witness10, ?_⟩
  decide +kernel

#print axioms upper10

def witness11 : List Square :=
  [⟨0,0,11⟩,⟨11,0,8⟩,⟨11,8,3⟩,⟨14,8,5⟩,⟨0,11,7⟩,
   ⟨7,11,6⟩,⟨13,11,1⟩,⟨13,12,1⟩,⟨13,13,4⟩,⟨17,13,2⟩,
   ⟨17,15,2⟩,⟨7,17,1⟩,⟨8,17,1⟩,⟨9,17,10⟩,⟨0,18,9⟩]

theorem upper11 : Feasible 11 4 := by
  refine ⟨19, 27, witness11, ?_⟩
  decide +kernel

#print axioms upper11

def witness12 : List Square :=
  [⟨0,0,12⟩,⟨12,0,9⟩,⟨12,9,9⟩,⟨0,12,8⟩,⟨8,12,4⟩,
   ⟨8,16,4⟩,⟨12,18,2⟩,⟨14,18,7⟩,⟨0,20,6⟩,⟨6,20,3⟩,
   ⟨9,20,5⟩,⟨6,23,3⟩,⟨9,25,1⟩,⟨10,25,11⟩,⟨0,26,10⟩]

theorem upper12 : Feasible 12 3 := by
  refine ⟨21, 36, witness12, ?_⟩
  decide +kernel

#print axioms upper12

def witness13 : List Square :=
  [⟨0,0,13⟩,⟨13,0,8⟩,⟨21,0,7⟩,⟨21,7,1⟩,⟨22,7,6⟩,
   ⟨13,8,4⟩,⟨17,8,5⟩,⟨13,12,3⟩,⟨16,12,1⟩,⟨16,13,12⟩,
   ⟨0,13,11⟩,⟨11,13,2⟩,⟨11,15,5⟩,⟨11,20,5⟩,⟨0,24,10⟩,
   ⟨10,24,1⟩,⟨10,25,9⟩,⟨19,25,9⟩]

theorem upper13 : Feasible 13 5 := by
  refine ⟨28, 34, witness13, ?_⟩
  decide +kernel

#print axioms upper13

def witness14 : List Square :=
  [⟨0,0,14⟩,⟨14,0,11⟩,⟨14,11,3⟩,⟨17,11,8⟩,⟨0,14,12⟩,
   ⟨12,14,5⟩,⟨12,19,13⟩,⟨0,26,12⟩,⟨12,32,7⟩,⟨19,32,6⟩,
   ⟨19,38,6⟩,⟨0,38,10⟩,⟨10,38,1⟩,⟨11,38,1⟩,⟨10,39,9⟩,
   ⟨19,44,4⟩,⟨23,44,2⟩,⟨23,46,2⟩]

theorem upper14 : Feasible 14 4 := by
  refine ⟨25, 48, witness14, ?_⟩
  decide +kernel

#print axioms upper14

theorem minimum10_le_three {k : Nat} (hk : IsMinimum 10 k) : k ≤ 3 :=
  hk.2 3 upper10

theorem not_five : ¬ IsMinimum 10 5 := by
  intro h
  exact (by decide : ¬ 5 ≤ 3) (minimum10_le_three h)

#print axioms minimum10_le_three
#print axioms not_five

end A365236
