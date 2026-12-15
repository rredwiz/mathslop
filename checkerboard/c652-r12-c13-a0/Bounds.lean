import Std
/-!
A kernel-checked margin reduction for the 22 by 22 checkerboard.
This supports the candidate-profile calculation. It does NOT check the two
subsequent finite enumerations or prove infeasibility.
-/
namespace Neighbor652

abbrev Pt := Fin 22 × Fin 11
def x (p : Pt) := p.1.val
def y (p : Pt) := 2*p.2.val + x p % 2
def u (p : Pt) := (x p + y p)/2
def v (p : Pt) := (x p + 20 - y p)/2 -- index v represents (x-y)/2 + 10
def w (h i : Nat) := (i-h + (h-i))^2

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem pointwise : ∀ p : Pt, x p < 22 ∧ y p < 22 ∧ u p < 22 ∧ v p < 21 ∧
    w 11 (x p) + w 11 (y p) = 2*(w 11 (u p) + w 10 (v p)) := by
  have h : ∀ a : Fin 22, ∀ b : Fin 11, x (a,b) < 22 ∧ y (a,b) < 22 ∧
      u (a,b) < 22 ∧ v (a,b) < 21 ∧ w 11 (x (a,b)) + w 11 (y (a,b)) =
      2*(w 11 (u (a,b)) + w 10 (v (a,b))) := by decide +kernel
  intro p
  exact h p.1 p.2

def tally : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tally n f + f n

def hist (d : Pt → Nat) : List Pt → Nat → Nat
  | [], _ => 0
  | a::ps, i => hist d ps i + if i = d a then 1 else 0

def moment (d : Pt → Nat) (n : Nat) (ps : List Pt) (f : Nat → Nat) :=
  tally n (fun i => f i * hist d ps i)
def twos (d : Pt → Nat) (n : Nat) (ps : List Pt) :=
  tally n (fun i => if hist d ps i = 2 then 1 else 0)
def cap (d : Pt → Nat) (n : Nat) (ps : List Pt) := ∀ i < n, hist d ps i ≤ 2

theorem step (a : Pt) (d : Pt → Nat) (n : Nat) (ps : List Pt) (f : Nat → Nat) :
   moment d n (a::ps) f = moment d n ps f + if d a < n then f (d a) else 0 := by
  induction n with
  | zero => simp [moment,tally]
  | succ n ih =>
    unfold moment at *
    rw [tally,tally,ih,hist,Nat.mul_add]
    by_cases h : n = d a
    · subst n; simp; omega
    · rw [if_neg h, Nat.mul_zero]
      split <;> split <;> omega

theorem size (d : Pt → Nat) (n : Nat) (ps : List Pt) (h : ∀ p, d p < n) :
    moment d n ps (fun _ => 1) = ps.length := by
  induction ps with
  | nil =>
    clear h
    unfold moment
    simp [hist]
    induction n with
    | zero => rfl
    | succ n ih => simp [tally,hist,ih]
  | cons a ps ih => rw [step, if_pos (h a), ih, List.length_cons]

theorem identity (ps : List Pt) :
    moment x 22 ps (w 11) + moment y 22 ps (w 11) =
       2*(moment u 22 ps (w 11) + moment v 21 ps (w 10)) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨hx,hy,hu,hv,hw⟩ := pointwise a
    rw [step,step,step,step,if_pos hx,if_pos hy,if_pos hu,if_pos hv]
    omega

theorem upper (d : Pt → Nat) (n : Nat) (ps : List Pt) (hc : cap d n ps) :
    moment d n ps (w 11) ≤ 25 * twos d n ps + tally n (fun i => w 11 i + (w 11 i - 25)) := by
  unfold moment twos
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have hn := hc n (Nat.lt_succ_self n)
    specialize ih (fun i hi => hc i (by omega))
    rw [tally,tally,tally]
    have : hist d ps n = 0 ∨ hist d ps n = 1 ∨ hist d ps n = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp at ih ⊢ <;> omega

theorem lower (d : Pt → Nat) (n : Nat) (ps : List Pt) (hc : cap d n ps) (r : Nat) :
    81 * moment d n ps (fun _ => 1) ≤ moment d n ps (w r) + 17 * twos d n ps +
       tally n (fun i => (81-w r i)+(64-w r i)) := by
  unfold moment twos
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have hn := hc n (Nat.lt_succ_self n)
    specialize ih (fun i hi => hc i (by omega))
    rw [tally,tally,tally,tally]
    have : hist d ps n = 0 ∨ hist d ps n = 1 ∨ hist d ps n = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> simp at ih ⊢ <;> omega

theorem bounds (ps : List Pt) (h : ps.length = 34)
    (cx : cap x 22 ps) (cy : cap y 22 ps) (cu : cap u 22 ps) (cv : cap v 21 ps)
    (tx : twos x 22 ps = 13) (ty : twos y 22 ps = 12)
    (tu : twos u 22 ps = 16) (tv : twos v 21 ps = 16) :
    1635 ≤ moment x 22 ps (w 11) ∧ moment x 22 ps (w 11) ≤ 1722 ∧
    1610 ≤ moment y 22 ps (w 11) ∧ moment y 22 ps (w 11) ≤ 1697 ∧
    833 ≤ moment u 22 ps (w 11) ∧ moment u 22 ps (w 11) ≤ 876 ∧
    833 ≤ moment v 21 ps (w 10) ∧ moment v 21 ps (w 10) ≤ 876 := by
  have ha : tally 22 (fun i => w 11 i + (w 11 i - 25)) = 1397 := by decide
  have hb : tally 22 (fun i => (81-w 11 i)+(64-w 11 i)) = 1649 := by decide
  have hd : tally 21 (fun i => (81-w 10 i)+(64-w 10 i)) = 1649 := by decide
  have hx := upper x 22 ps cx
  have hy := upper y 22 ps cy
  have hu := lower u 22 ps cu 11
  have hv := lower v 21 ps cv 10
  rw [size u 22 ps (fun p => (pointwise p).2.2.1), h] at hu
  rw [size v 21 ps (fun p => (pointwise p).2.2.2.1), h] at hv
  have := identity ps
  omega
-- The first moments and odd-coordinate checks used by the profile join.
theorem join (ps : List Pt) :
    moment x 22 ps id + 10*ps.length = moment u 22 ps id + moment v 21 ps id ∧
    moment y 22 ps id + moment v 21 ps id = moment u 22 ps id + 10*ps.length ∧
    moment x 22 ps (fun i => i%2) = moment y 22 ps (fun i => i%2) := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a ps ih =>
    obtain ⟨hx,hy,hu,hv,_⟩ := pointwise a
    have hp : x a + 10 = u a + v a ∧ y a + v a = u a + 10 ∧ x a % 2 = y a % 2 := by
      unfold u v y at *
      omega
    simp only [step,if_pos hx,if_pos hy,if_pos hu,if_pos hv,List.length_cons,id_eq]
    omega

#print axioms bounds
#print axioms join
end Neighbor652
