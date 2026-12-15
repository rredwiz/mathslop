import Arrange
import SweepAll
import Witnesses

namespace A365236
open TenProjection
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def firstTen : List Nat := [10,9,8,7,6,5,4,3,2,1]

theorem area_sizes (a b : Nat) : area (sizes a b) = 385+a*a+b*b := by
  have base : area firstTen = 385 := by decide
  change area (([b,a].filter (· > 0)) ++ firstTen) = _
  rw [area_append,base]
  cases a <;> cases b <;> simp [area] <;> omega

theorem excludes {W H : Nat} {l : Tiles} (til : Tiling W H l) (oriented : W≤H)
    (a b t : TenBound.Square)
    (shape : l.map Square.side = sizes a.side b.side)
    (order : a.side ≤ b.side) (ten : t.side = 10)
    (ia : TenBound.Inside W H a) (ib : TenBound.Inside W H b) (it : TenBound.Inside W H t)
    (ab : TenBound.Apart a b) (at' : TenBound.Apart a t) (bt : TenBound.Apart b t) :
    False := by
  have equation := til.areaEq
  rw [shape,area_sizes] at equation
  have cap := TenBound.cap a b t order ten ia ib it ab at' bt equation
  have s : W*W ≤ 385 + a.side*a.side + b.side*b.side :=
    equation ▸ Nat.mul_le_mul_left W oriented
  have ab48 : a.side ≤ 48 := Nat.le_trans order cap
  have compact : W < 128 := by
    have u := Nat.mul_le_mul cap cap
    have v := Nat.mul_le_mul ab48 ab48
    apply Nat.lt_of_not_ge
    intro j
    have z := Nat.mul_le_mul j j
    omega
  have w10 : 10≤W := by have h := it.1;omega
  have wb : b.side ≤ W := Nat.le_trans (Nat.le_add_left _ _) ib.1
  have divides : (385 + a.side*a.side + b.side*b.side) % W = 0 := by
    rw [← equation,Nat.mul_mod_right]
  have n : l.length ≤ 12 := by
    have q := congrArg List.length shape
    rw [List.length_map,sizes,List.length_append] at q
    have bnd := List.length_filter_le (p:=fun s : Nat => decide (s>0)) (l:=[b.side,a.side])
    simp only [List.length_cons,List.length_nil] at bnd q
    omega
  have bad := noSweep a.side b.side W order (by omega) w10 wb s divides
  have ok := til.sweep compact n
  rw [shape] at ok
  have ht : (385 + a.side*a.side + b.side*b.side) / W = H := by
    rw [← equation,Nat.mul_div_cancel_left _ (by omega : 0<W)]
  rw [ht,ok] at bad
  cases bad

theorem excludes2 {W H : Nat} {a b t : Square} {m : Tiles}
    (til : Tiling W H (b::a::t::m)) (orient : W≤H)
    (ord : a.side≤b.side) (ten : t.side=10)
    (mand : (t::m).map Square.side = firstTen) : False := by
  have bpos := (til.proper b (.head _)).1
  have apos := (til.proper.tail a (.head _)).1
  refine excludes til orient (cp a) (cp b) (cp t) ?_ ord ten
    til.proper.tail.inBox til.proper.inBox til.proper.tail.tail.inBox
    ?_ (til.atMost.tail.apart til.proper.tail (.head _))
       (til.atMost.apart til.proper (.tail _ (.head _)))
  · change (b::a::t::m).map Square.side = sizes a.side b.side
    rw [List.map_cons,List.map_cons,mand]
    simp [sizes,firstTen,bpos,apos]
  · have ba : TenBound.Apart (cp b) (cp a) := til.atMost.apart til.proper (.head _)
    exact ba.imp Or.symm Or.symm

theorem minimum10 : IsMinimum 10 3 := by
  refine ⟨upper10,?_⟩
  intro k feasible
  by_cases hk : 3≤k
  · exact hk
  exfalso
  have nd : firstTen.Nodup := by decide
  have pos : ∀ i ∈ firstTen, 1≤i ∧ i≤10 := by
    intro i hi; simp [firstTen] at hi; omega
  obtain ⟨W,H,m,e,order,til,mand,len⟩ := normalized feasible firstTen nd pos rfl
  cases m with
  | nil => cases mand
  | cons t m =>
    have ten : t.side = 10 := (List.cons.inj mand).1
    cases e with
    | nil =>
      have ti : Tiling W H (t::m) := til
      refine excludes ti order dummy dummy (cp t) ?_ (Nat.le_refl _) ten
        (dummyInside W H) (dummyInside W H) ti.proper.inBox (dummyApart _)
        (dummyApart _) (dummyApart _)
      exact mand
    | cons b e =>
      cases e with
      | nil =>
        have ti : Tiling W H (b::t::m) := til
        have bpos := (ti.proper b (.head _)).1
        refine excludes ti order dummy (cp b) (cp t) ?_ (Nat.zero_le _) ten
          (dummyInside W H) ti.proper.inBox ti.proper.tail.inBox (dummyApart _)
          (dummyApart _) (ti.atMost.apart ti.proper (.head _))
        change (b::t::m).map Square.side = sizes 0 b.side
        rw [List.map_cons,mand]
        simp [sizes,firstTen,bpos]
      | cons a tail =>
        cases tail with
        | cons x r => simp only [List.length_cons] at len; omega
        | nil =>
          have ti : Tiling W H (b::a::t::m) := til
          cases Nat.le_total a.side b.side with
          | inl ab => exact excludes2 ti order ab ten mand
          | inr ba => exact excludes2 (ti.perm (List.Perm.swap a b (t::m))) order ba ten mand

#print axioms minimum10
end A365236

