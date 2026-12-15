import Axis

namespace A365236.Axis
variable {α : Type} (c : Axis α)

open Classical in
noncomputable def index (x : α) : Nat :=
  if h : ∃ i, x = c.atNat i then h.choose else 0

theorem recover {x : α} (h : ∃ i, x = c.atNat i) : x = c.atNat (c.index x) := by
  rw [index,dif_pos h]
  exact h.choose_spec

noncomputable def lower (s : Box α) : Square := ⟨c.index s.x,c.index s.y,s.side⟩
def lift (s : Square) : Box α := ⟨c.atNat s.x,c.atNat s.y,s.side⟩

theorem restore {w h : Nat} {l : List (Box α)} (d : c.Diagram w h l)
    (s : Box α) (hs : s ∈ l) : c.lift (c.lower s) = s := by
  have v := c.endpoints d s hs
  unfold lower lift
  dsimp only
  rw [← c.recover v.1,← c.recover v.2]

theorem fits_iff (s : Square) (w h : Nat) :
    (0 < (c.lift s).side ∧ c.inside w (c.lift s).x (c.lift s).side ∧
      c.inside h (c.lift s).y (c.lift s).side) ↔
      (0 < s.side ∧ s.x+s.side ≤ w ∧ s.y+s.side ≤ h) := by
  simp only [lift,inside,c.shift_mark,c.mark,Nat.zero_le,true_and]

theorem locate {w : Nat} {x : α} (hx : c.within w x) :
    ∃ i : Nat, i<w ∧ c.le (c.atNat i) x ∧ ¬ c.le (c.atNat (i+1)) x := by
  induction w with
  | zero => exact False.elim (hx.2 hx.1)
  | succ n ih =>
    by_cases f : c.le (c.atNat n) x
    · exact ⟨n,Nat.lt_succ_self _,f,hx.2⟩
    obtain ⟨i,hi,g⟩ := ih ⟨hx.1,f⟩
    exact ⟨i,Nat.lt_succ_of_lt hi,g⟩

theorem at_index {i : Nat} {x : α} (hx : c.le (c.atNat i) x ∧ ¬ c.le (c.atNat (i+1)) x)
    (j : Nat) : c.le (c.atNat j) x ↔ j ≤ i := by
  constructor
  · intro a
    apply Nat.le_of_not_lt
    intro b
    exact hx.2 (c.trans (c.mark.mpr b) a)
  · intro b
    exact c.trans (c.mark.mpr b) hx.1

theorem test_lift {i j : Nat} {x y : α}
    (hx : c.le (c.atNat i) x ∧ ¬ c.le (c.atNat (i+1)) x)
    (hy : c.le (c.atNat j) y ∧ ¬ c.le (c.atNat (j+1)) y)
    (s : Square) : c.test x y (c.lift s) = covers s i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [test_iff,hit,lift,span,c.shift_mark,c.at_index hx,c.at_index hy,
    covers,decide_eq_true_eq,Nat.not_le,and_assoc]

theorem at_mark (i : Nat) :
    c.le (c.atNat i) (c.atNat i) ∧ ¬ c.le (c.atNat (i+1)) (c.atNat i) :=
  ⟨c.refl _,fun h => Nat.not_succ_le_self _ (c.mark.mp h)⟩

theorem in_mark {i w : Nat} (u : i<w) : c.within w (c.atNat i) :=
  ⟨c.mark.mpr (Nat.zero_le _),fun z => Nat.not_le_of_lt u (c.mark.mp z)⟩

theorem toGrid {n k : Nat} (diagram : c.Possible n k) : Feasible n k := by
  obtain ⟨w,h,l,wp,hp,len,mand,d⟩ := diagram
  refine ⟨w,h,l.map c.lower,wp,hp,?_,?_,?_,?_⟩
  · rw [List.length_map,len]
  · intro i
    obtain ⟨s,hs,e⟩ := mand i
    exact List.any_eq_true.mpr ⟨c.lower s,List.mem_map_of_mem hs,decide_eq_true e⟩
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    apply decide_eq_true
    apply (c.fits_iff _ _ _).mp
    rw [c.restore d s hs]
    exact d.fit _ hs
  · intro x y
    rw [List.filter_map,List.length_map]
    have eq : l.filter ((fun t => covers t x.val y.val) ∘ c.lower) =
        l.filter (c.test (c.atNat x.val) (c.atNat y.val)) := by
      apply List.filter_congr
      intro s hs
      change covers (c.lower s) x.val y.val = _
      rw [← c.test_lift (c.at_mark x.val) (c.at_mark y.val),c.restore d s hs]
    rw [eq]
    exact d.once _ _ (c.in_mark x.isLt) (c.in_mark y.isLt)

theorem fromGrid {n k : Nat} (grid : Feasible n k) : c.Possible n k := by
  obtain ⟨w,h,l,wp,hp,len,mand,fit,once⟩ := grid
  refine ⟨w,h,l.map c.lift,wp,hp,?_,?_,⟨?_,?_⟩⟩
  · rw [List.length_map,len]
  · intro i
    obtain ⟨s,hs,e⟩ := List.any_eq_true.mp (mand i)
    exact ⟨c.lift s,List.mem_map_of_mem hs,of_decide_eq_true e⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (c.fits_iff _ _ _).mpr (of_decide_eq_true (List.all_eq_true.mp fit s hs))
  · intro x y hx hy
    obtain ⟨i,hi,u⟩ := c.locate hx
    obtain ⟨j,hj,v⟩ := c.locate hy
    rw [List.filter_map,List.length_map]
    have eq : c.test x y ∘ c.lift = fun s => covers s i j := funext (c.test_lift u v)
    rw [eq]
    exact once ⟨i,hi⟩ ⟨j,hj⟩

theorem iffGrid (n k : Nat) : c.Possible n k ↔ Feasible n k :=
  ⟨c.toGrid,c.fromGrid⟩

def Minimum (n k : Nat) : Prop :=
  c.Possible n k ∧ ∀ j, c.Possible n j → k ≤ j

theorem iffMin (n k : Nat) : c.Minimum n k ↔ IsMinimum n k := by
  simp only [Minimum,IsMinimum,c.iffGrid]

#print axioms iffGrid
#print axioms iffMin
end A365236.Axis

