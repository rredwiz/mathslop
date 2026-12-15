import Problem

/-!
A grid-alignment proof for half-open, axis-parallel square tilings.

The point coordinates are arbitrary, not restricted to the embedded
natural numbers. We use no completeness, density, or measurement theorem,
only the listed elementary laws of an ordered line with integer shifts.
All natural and real coordinate lines satisfy these laws.
-/
namespace A365236

structure Axis (α : Type) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  total : ∀ a b, le a b ∨ le b a
  atNat : Nat → α
  mark : ∀ {i j : Nat}, le (atNat i) (atNat j) ↔ i ≤ j
  shift : α → Nat → α
  shift_mark : ∀ i j, shift (atNat i) j = atNat (i+j)
  positive : ∀ x n, 0 < n → ¬ le (shift x n) x

structure Box (α : Type) where
  x : α
  y : α
  side : Nat

namespace Axis
variable {α : Type} (c : Axis α)

def within (w : Nat) (x : α) : Prop :=
  c.le (c.atNat 0) x ∧ ¬ c.le (c.atNat w) x

def inside (w : Nat) (x : α) (side : Nat) : Prop :=
  c.le (c.atNat 0) x ∧ c.le (c.shift x side) (c.atNat w)

def span (z : α) (side : Nat) (p : α) : Prop :=
  c.le z p ∧ ¬ c.le (c.shift z side) p

def hit (s : Box α) (x y : α) : Prop :=
  c.span s.x s.side x ∧ c.span s.y s.side y

open Classical in
noncomputable def test (x y : α) (s : Box α) : Bool :=
  decide (c.hit s x y)

theorem test_iff (s : Box α) (x y : α) : c.test x y s = true ↔ c.hit s x y := by
  simp only [test,decide_eq_true_eq]

structure Diagram (w h : Nat) (l : List (Box α)) : Prop where
  fit : ∀ s ∈ l, 0 < s.side ∧ c.inside w s.x s.side ∧ c.inside h s.y s.side
  once : ∀ x y, c.within w x → c.within h y → (l.filter (c.test x y)).length = 1

def Possible (n k : Nat) : Prop :=
  ∃ (w h : Nat) (l : List (Box α)), 0 < w ∧ 0 < h ∧ l.length = n + k ∧
    (∀ i : Fin n, ∃ s ∈ l, s.side = i.val+1) ∧ c.Diagram w h l

theorem inside_start {w u : Nat} {x : α} (fit : c.inside w x u) (pos : 0<u) :
    c.within w x :=
  ⟨fit.1,fun h => c.positive x u pos (c.trans fit.2 h)⟩

theorem touch {w h : Nat} {l : List (Box α)} (d : c.Diagram w h l)
    (x y : α) (hx : c.within w x) (hy : c.within h y) :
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

theorem align {l : List (Box α)} {w h : Nat} (p q : Box α → α)
    (fit : ∀ s ∈ l, 0 < s.side ∧ c.inside w (p s) s.side ∧ c.inside h (q s) s.side)
    (touches : ∀ x y, c.within w x → c.within h y →
      ∃ t ∈ l, (c.span (p t) t.side x ∧ c.span (q t) t.side y) ∧
        ∀ u ∈ l, (c.span (p u) u.side x ∧ c.span (q u) u.side y) → u=t)
    (s : Box α) (hs : s ∈ l) : ∃ i : Nat, p s = c.atNat i := by
  have aux (n : Nat) : ∀ r ∈ l, c.le (p r) (c.atNat n) → ∃ i : Nat, p r = c.atNat i := by
    induction n with
    | zero =>
      intro r hr b
      exact ⟨0,c.antisymm b (fit r hr).2.1.1⟩
    | succ n ih =>
      intro r hr b
      by_cases lower : c.le (p r) (c.atNat n)
      · exact ih r hr lower
      by_cases upper : c.le (c.atNat (n+1)) (p r)
      · exact ⟨n+1,c.antisymm b upper⟩
      exfalso
      have j := fit r hr
      have rn : c.le (c.atNat n) (p r) := (c.total _ _).resolve_left lower
      have ri := c.inside_start j.2.1 j.1
      have rj := c.inside_start j.2.2 j.1
      have ni : c.within w (c.atNat n) :=
        ⟨c.mark.mpr (Nat.zero_le _),fun k => ri.2 (c.trans k rn)⟩
      obtain ⟨t,ht,k,_⟩ := touches (c.atNat n) (q r) ni rj
      obtain ⟨m,mx⟩ := ih t ht k.1.1
      have endLE : c.le (c.atNat (n+1)) (c.shift (p t) t.side) := by
        have old := k.1.2
        rw [mx,c.shift_mark,c.mark] at old
        rw [mx,c.shift_mark,c.mark]
        omega
      have both : c.span (p t) t.side (p r) :=
        ⟨c.trans k.1.1 rn,fun h1 => upper (c.trans endLE h1)⟩
      obtain ⟨u,_,_,only⟩ := touches (p r) (q r) ri rj
      have eu := only t ht ⟨both,k.2⟩
      have er := only r hr
        ⟨⟨c.refl _,c.positive _ _ j.1⟩,⟨c.refl _,c.positive _ _ j.1⟩⟩
      have e : r = t := er.trans eu.symm
      exact lower (e.symm ▸ k.1.1)
  have z := fit s hs
  have x := (c.inside_start z.2.1 z.1).2
  exact aux w s hs ((c.total _ _).resolve_left x)

theorem endpoints {w h : Nat} {l : List (Box α)} (d : c.Diagram w h l)
    (s : Box α) (hs : s ∈ l) :
    (∃ i : Nat, s.x = c.atNat i) ∧ (∃ j : Nat, s.y = c.atNat j) := by
  refine ⟨c.align Box.x Box.y d.fit (c.touch d) s hs,?_⟩
  refine c.align (l:=l) (w:=h) (h:=w) Box.y Box.x ?_ ?_ s hs
  · intro t ht
    have a := d.fit t ht
    exact ⟨a.1,a.2.2,a.2.1⟩
  · intro y x hy hx
    obtain ⟨t,ht,k,one⟩ := c.touch d x y hx hy
    exact ⟨t,ht,⟨k.2,k.1⟩,fun u hu hit' => one u hu ⟨hit'.2,hit'.1⟩⟩

#print axioms endpoints
end Axis
end A365236

