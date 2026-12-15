import Equiv

/-!
The rectangle dimensions need not be integral by hypothesis. Their
integrality follows by walking along the two outer sides from the origin.
Half-open coverage is used throughout, as in Axis.lean.
-/
namespace A365236.Axis
variable {α : Type} (c : Axis α)

def across (w x : α) : Prop := c.le (c.atNat 0) x ∧ ¬ c.le w x

def contained (w x : α) (n : Nat) : Prop :=
  c.le (c.atNat 0) x ∧ c.le (c.shift x n) w

structure Rectangle (w h : α) (l : List (Box α)) : Prop where
  width : ¬ c.le w (c.atNat 0)
  height : ¬ c.le h (c.atNat 0)
  fit : ∀ s ∈ l, 0 < s.side ∧ c.contained w s.x s.side ∧ c.contained h s.y s.side
  once : ∀ x y, c.across w x → c.across h y → (l.filter (c.test x y)).length = 1

def GeneralPossible (n k : Nat) : Prop :=
  ∃ (w h : α) (l : List (Box α)), l.length = n + k ∧
    (∀ i : Fin n, ∃ s ∈ l, s.side = i.val+1) ∧ c.Rectangle w h l

def GeneralMinimum (n k : Nat) : Prop :=
  c.GeneralPossible n k ∧ ∀ j, c.GeneralPossible n j → k ≤ j

theorem contact {w h : α} {l : List (Box α)} (d : c.Rectangle w h l)
    (x y : α) (hx : c.across w x) (hy : c.across h y) :
    ∃ s ∈ l, c.hit s x y ∧ ∀ t ∈ l, c.hit t x y → t = s := by
  obtain ⟨s,e⟩ := List.length_eq_one_iff.mp (d.once x y hx hy)
  have m : s ∈ l.filter (c.test x y) := by rw [e]; exact .head _
  have p := List.mem_filter.mp m
  refine ⟨s,p.1,(c.test_iff _ _ _).mp p.2,?_⟩
  intro t ht v
  have q := List.mem_filter.mpr (show t ∈ l ∧ c.test x y t = true from
    ⟨ht,(c.test_iff _ _ _).mpr v⟩)
  rw [e] at q
  exact List.mem_singleton.mp q

/-- The remaining slice starts at marker i and ends at an arbitrary w. -/
theorem reach (w : α) (x : Box α → α) (active : Box α → Prop)
    (l : List (Box α)) (i : Nat)
    (base : c.le (c.atNat i) w)
    (fit : ∀s ∈ l, active s →
      0 < s.side ∧ c.le (c.atNat i) (x s) ∧ c.le (c.shift (x s) s.side) w)
    (cover : ∀p, c.le (c.atNat i) p → ¬ c.le w p →
      ∃ t ∈ l, (active t ∧ c.span (x t) t.side p) ∧
       ∀s ∈ l, (active s ∧ c.span (x s) s.side p) → s=t) :
    ∃ j, w = c.atNat j := by
  classical
  by_cases stop : c.le w (c.atNat i)
  · exact ⟨i,c.antisymm stop base⟩
  obtain ⟨t,ht,⟨act,tsp⟩,_⟩ := cover (c.atNat i) (c.refl _) stop
  obtain ⟨_,lo,hi⟩ := fit t ht act
  have start : x t = c.atNat i := c.antisymm tsp.1 lo
  let j := i+t.side
  have ends : c.shift (x t) t.side = c.atNat j := by rw [start,c.shift_mark]
  rw [ends] at hi
  let keep := fun s => decide (c.le (c.atNat j) (x s))
  let rest := l.filter keep
  have lt : rest.length < l.length := by
    apply Nat.lt_of_le_of_ne (List.length_filter_le keep l)
    intro eq
    have survives := List.length_filter_eq_length_iff.mp eq t ht
    have f : c.le (c.atNat j) (x t) := of_decide_eq_true survives
    rw [start,← ends] at f
    exact tsp.2 f
  refine reach w x active rest j hi ?_ ?_
  · intro s hs a
    obtain ⟨old,ret⟩ := List.mem_filter.mp hs
    have f := fit s old a
    exact ⟨f.1,of_decide_eq_true ret,f.2.2⟩
  · intro p pi pw
    have ij : c.le (c.atNat i) (c.atNat j) := c.mark.mpr (Nat.le_add_right _ _)
    obtain ⟨r,hr,⟨ra,rp⟩,one⟩ := cover p (c.trans ij pi) pw
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,⟨ra,rp⟩,
      fun s hs ok => one s (List.mem_filter.mp hs).1 ok⟩
    apply decide_eq_true
    apply Classical.byContradiction
    intro h
    obtain ⟨pos,rx,_⟩ := fit r hr ra
    have rw' : ¬ c.le w (x r) := fun a => pw (c.trans a rp.1)
    obtain ⟨u,_,_,unique⟩ := cover (x r) rx rw'
    have re := unique r hr ⟨ra,c.refl _,c.positive _ _ pos⟩
    have te := unique t ht ⟨act,by rw [start];exact rx,by rw [ends];exact h⟩
    have rt : r = t := re.trans te.symm
    rw [span,rt,ends] at rp
    exact rp.2 pi
termination_by l.length
decreasing_by exact lt

theorem dimensions {w h : α} {l : List (Box α)} (d : c.Rectangle w h l) :
    ∃ i j : Nat, w = c.atNat i ∧ h = c.atNat j := by
  let z := c.atNat 0
  have insideX : c.across w z := ⟨c.refl _,d.width⟩
  have insideY : c.across h z := ⟨c.refl _,d.height⟩
  have iw : ∃ i, w = c.atNat i := by
    refine c.reach w Box.x (fun t => c.span t.y t.side z) l 0
      ((c.total _ _).resolve_left d.width) ?_ ?_
    · intro s hs _
      have f := d.fit s hs
      exact ⟨f.1, f.2.1⟩
    · intro p pi pw
      obtain ⟨t,ht,k,one⟩ := c.contact d p z ⟨pi,pw⟩ insideY
      exact ⟨t,ht,⟨k.2,k.1⟩,fun u hu a => one u hu ⟨a.2,a.1⟩⟩
  have ih : ∃ j, h = c.atNat j := by
    refine c.reach h Box.y (fun t => c.span t.x t.side z) l 0
      ((c.total _ _).resolve_left d.height) ?_ ?_
    · intro s hs _
      have f := d.fit s hs
      exact ⟨f.1, f.2.2⟩
    · intro p pi ph
      exact c.contact d z p insideX ⟨pi,ph⟩
  obtain ⟨i,wi⟩ := iw
  obtain ⟨j,hj⟩ := ih
  exact ⟨i,j,wi,hj⟩

theorem iffPossible (n k : Nat) : c.GeneralPossible n k ↔ c.Possible n k := by
  constructor
  · rintro ⟨w,h,l,len,mand,d⟩
    obtain ⟨i,j,rfl,rfl⟩ := c.dimensions d
    have p : 0<i := Nat.lt_of_not_ge (fun z => d.width (c.mark.mpr z))
    have q : 0<j := Nat.lt_of_not_ge (fun z => d.height (c.mark.mpr z))
    exact ⟨i,j,l,p,q,len,mand,d.fit,d.once⟩
  · rintro ⟨i,j,l,p,q,len,mand,d⟩
    exact ⟨c.atNat i,c.atNat j,l,len,mand,
      fun u => Nat.not_le_of_lt p (c.mark.mp u),
      fun v => Nat.not_le_of_lt q (c.mark.mp v),d.fit,d.once⟩

theorem iffGeneralGrid (n k : Nat) : c.GeneralPossible n k ↔ Feasible n k :=
  (c.iffPossible n k).trans (c.iffGrid n k)

theorem iffGeneralMin (n k : Nat) : c.GeneralMinimum n k ↔ IsMinimum n k := by
  simp only [GeneralMinimum,IsMinimum,c.iffGeneralGrid]

#print axioms dimensions
#print axioms iffGeneralGrid
#print axioms iffGeneralMin
end A365236.Axis

