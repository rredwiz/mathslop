import Std

namespace TenBound
structure Square where
  x : Nat
  y : Nat
  side : Nat
  deriving Repr, DecidableEq

def Inside (W H : Nat) (s : Square) :=
  s.x+s.side ≤ W ∧ s.y+s.side ≤ H

def Separate (x a y b : Nat) := x+a ≤ y ∨ y+b ≤ x

def Apart (p q : Square) :=
  Separate p.x p.side q.x q.side ∨ Separate p.y p.side q.y q.side

theorem chain2 {x y a b n : Nat} (xy : x+a ≤ y) (hy : y+b ≤ n) :
    a+b ≤ n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left a x) xy) b) hy

theorem two {x y a b n : Nat}
    (hx : x+a ≤ n) (hy : y+b ≤ n) (d : Separate x a y b) :
    a+b ≤ n := by
  cases d with
  | inl l => exact chain2 l hy
  | inr r => rw [Nat.add_comm]; exact chain2 r hx

theorem chain3 {x y z a b c n : Nat}
    (xy : x+a ≤ y) (yz : y+b ≤ z) (hz : z+c ≤ n) :
    a+b+c ≤ n :=
  Nat.le_trans (Nat.add_le_add_right (chain2 xy yz) c) hz

theorem ordered {x y z a b c n : Nat}
    (hy : y+b ≤ n) (hz : z+c ≤ n)
    (d : x+a ≤ y) (e : Separate x a z c) (f : Separate y b z c) :
    a+b+c ≤ n := by
  cases f with
  | inl yz => exact chain3 d yz hz
  | inr zy =>
    cases e with
    | inl xz => rw [Nat.add_right_comm]; exact chain3 xz zy hy
    | inr zx =>
      rw [Nat.add_comm (a+b) c, ← Nat.add_assoc]
      exact chain3 zx d hy

theorem three {x y z a b c n : Nat}
    (hx : x+a ≤ n) (hy : y+b ≤ n) (hz : z+c ≤ n)
    (d : Separate x a y b) (e : Separate x a z c) (f : Separate y b z c) :
    a+b+c ≤ n := by
  cases d with
  | inl l => exact ordered hy hz l e f
  | inr r => rw [Nat.add_comm a b]; exact ordered hx hz r f e

theorem finite : ∀ a : Fin 39,
    385+a.val*a.val < 49*a.val ∨ 385+a.val*a.val < 49*10 := by
  decide +kernel

theorem cancel {x y z : Nat} (h : x+z ≤ y+z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

theorem addMul (x y z : Nat) : (x+y)*z=x*z+y*z := by
  rw [Nat.mul_comm (x+y),Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem numeric {a b W H : Nat} (hab : a ≤ b)
    (sum : W*H = 385 + a*a + b*b)
    (hW : b ≤ W) (hH : a+b ≤ H)
    (pair : b+10 ≤ W ∨ b+10 ≤ H)
    (triple : a+10 ≤ W ∨ a+b+10 ≤ H) :
    b ≤ 48 := by
  cases Nat.lt_or_ge b 49 with
  | inl hb => exact Nat.le_of_lt_succ hb
  | inr hb =>
    have tmp := Nat.mul_le_mul hW hH
    rw [sum, Nat.mul_add] at tmp
    have br : b*a ≤ 385+a*a := cancel tmp
    have gl : b*10 ≤ 385+a*a := by
      cases pair with
      | inl L =>
        have z := Nat.mul_le_mul L (Nat.le_trans (Nat.le_add_left b a) hH)
        rw [sum, addMul, Nat.mul_comm 10 b,Nat.add_comm (b*b)] at z
        exact cancel z
      | inr R =>
        have z := Nat.mul_le_mul hW R
        rw [sum, Nat.mul_add, Nat.add_comm (b*b)] at z
        exact cancel z
    have small : a < 39 := by
      cases triple with
      | inl L =>
        have both := Nat.add_le_add (Nat.mul_le_mul L (Nat.le_refl a))
                                    (Nat.mul_le_mul hW (Nat.le_refl b))
        rw [addMul, ← Nat.mul_add] at both
        have big := Nat.le_trans both (Nat.mul_le_mul (Nat.le_refl W) hH)
        rw [sum] at big
        have q := cancel big
        rw [Nat.add_comm (a*a) (10*a)] at q
        have m : 10*a ≤ 385 := cancel q
        apply Nat.lt_of_not_ge
        intro high
        exact (by decide : ¬ 10*39 ≤ 385) (Nat.le_trans (Nat.mul_le_mul_left 10 high) m)
      | inr R =>
        have x := Nat.mul_le_mul hW R
        rw [sum,Nat.mul_add,Nat.mul_add] at x
        have y := Nat.mul_le_mul hab (Nat.le_refl a)
        have z := Nat.le_trans (Nat.add_le_add_right
                                (Nat.add_le_add_right y (b*b)) (b*10)) x
        rw [Nat.add_comm (a*a+b*b) (b*10), Nat.add_assoc 385] at z
        have m : b*10 ≤ 385 := cancel z
        exact False.elim ((by decide : ¬ 49*10 ≤ 385)
          (Nat.le_trans (Nat.mul_le_mul_right 10 hb) m))
    cases finite ⟨a,small⟩ with
    | inl z => exact False.elim ((Nat.not_le_of_lt z)
        (Nat.le_trans (Nat.mul_le_mul_right a hb) br))
    | inr z => exact False.elim ((Nat.not_le_of_lt z)
        (Nat.le_trans (Nat.mul_le_mul_right 10 hb) gl))

theorem cap {W H : Nat} (a b t : Square)
    (asize : a.side ≤ b.side) (tsize : t.side = 10)
    (ha : Inside W H a) (hb : Inside W H b) (ht : Inside W H t)
    (ab : Apart a b) (at' : Apart a t) (bt : Apart b t)
    (area : W*H = 385 + a.side*a.side + b.side*b.side) :
    b.side ≤ 48 := by
  have b10 : b.side+10 ≤ W ∨ b.side+10 ≤ H := by
    rw [← tsize]
    exact bt.imp (two hb.1 ht.1) (two hb.2 ht.2)
  cases ab with
  | inl h =>
    refine numeric (W:=H) (H:=W) asize ((Nat.mul_comm H W).trans area)
      (Nat.le_trans (Nat.le_add_left _ _) hb.2) (two ha.1 hb.1 h) b10.symm ?_
    rw [← tsize]
    cases at' with
    | inr av => exact .inl (two ha.2 ht.2 av)
    | inl ax =>
      cases bt with
      | inr bv => exact .inl (Nat.le_trans (Nat.add_le_add_right asize _) (two hb.2 ht.2 bv))
      | inl bx => exact .inr (three ha.1 hb.1 ht.1 h ax bx)
  | inr h =>
    refine numeric asize area (Nat.le_trans (Nat.le_add_left _ _) hb.1)
      (two ha.2 hb.2 h) b10 ?_
    rw [← tsize]
    cases at' with
    | inl ax => exact .inl (two ha.1 ht.1 ax)
    | inr av =>
      cases bt with
      | inl bx => exact .inl (Nat.le_trans (Nat.add_le_add_right asize _) (two hb.1 ht.1 bx))
      | inr bv => exact .inr (three ha.2 hb.2 ht.2 h av bv)

#print axioms cap
end TenBound
