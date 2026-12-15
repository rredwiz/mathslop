import Channels9240

/-!
# Bradford's bound for the least denominator

Compare K. Bradford, *Elemental Patterns from the Erdős Straus Conjecture*
(2024), Propositions 3–4, https://arxiv.org/pdf/2403.16047#page=3.
We give a direct proof of 2x ≤ p+1. For p ≡ 1 (mod 4), equality is
impossible, so we can use the strict 2x < p in the final search.
No existence claim for the unsolved residue classes is made.
-/

namespace ES242.Sharp

open ES242.Channels

/-- If x is above p/2 then y must be below p, since otherwise
    4/p ≤ 1/x + 2/p.  No primality is needed for this step. -/
theorem middle_lt {p x y z : Nat} (w : Witness p x y z)
    (hyz : y ≤ z) (hx : p < 2*x) : y < p := by
  by_cases h : y < p
  · exact h
  obtain ⟨_, hy, hz, he⟩ := w
  have h1 : p*(x*y) ≤ x*(y*z) := calc
    _ ≤ z*(x*y) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl
  have h2 : p*(x*z) ≤ x*(y*z) := calc
    _ ≤ y*(x*z) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl
  have hb : 4*x*(y*z) ≤ (2*x+p)*(y*z) := calc
    _ = p*(x*y)+p*(x*z)+p*(y*z) := by
      rw [← Nat.mul_assoc (4*x), he, Nat.mul_add, Nat.mul_add]
    _ ≤ x*(y*z)+x*(y*z)+p*(y*z) :=
      Nat.add_le_add_right (Nat.add_le_add h1 h2) _
    _ = _ := by rw [Nat.add_mul, Nat.mul_assoc 2, Nat.two_mul]
  have := Nat.le_of_mul_le_mul_right hb (Nat.mul_pos hy hz)
  omega

/-- When 2x > p the largest denominator has form kp. Cancelling
    p from the equation gives (4k−1)xy=pk(x+y), with p | (4k−1). -/
theorem large_denominator {p x y z : Nat} (hp : IsPrime p) (h4 : 4 < p)
    (w : Witness p x y z) (hxy : x ≤ y) (hyz : y ≤ z) (h : p < 2*x) :
    ∃ k : Nat, 0 < k ∧ z = p*k ∧ p ∣ 4*k-1 ∧ (4*k-1)*(x*y) = p*k*(x+y) := by
  have hm := middle_lt w hyz h
  obtain ⟨hx, hy, hz, he⟩ := w
  have hn4 : ¬p ∣ 4 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have hnx : ¬p ∣ x := fun hd => by have := Nat.le_of_dvd hx hd; omega
  have hny : ¬p ∣ y := fun hd => by have := Nat.le_of_dvd hy hd; omega
  have hnxy : ¬p ∣ x*y := fun hd => (primeSplit hp hd).elim hnx hny
  have hn : ¬p ∣ 4*x*y := by
    rw [Nat.mul_assoc]
    exact fun hd => (primeSplit hp hd).elim hn4 hnxy
  have hd : p ∣ 4*x*y*z := by rw [he]; exact Nat.dvd_mul_right _ _
  obtain ⟨k, rfl⟩ := (primeSplit hp hd).resolve_left hn
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) hz
  have hc : 4*k*(x*y) = x*y + p*k*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    calc
      _ = 4*x*y*(p*k) := by ac_rfl
      _ = _ := by rw [he, Nat.mul_add (p*k)]; ac_rfl
  have hr : (4*k-1)*(x*y) = p*k*(x+y) := by
    rw [Nat.sub_mul, Nat.one_mul, hc]
    omega
  have hdiv : p ∣ (4*k-1)*(x*y) := by
    rw [hr]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  exact ⟨k, hk, rfl, (primeSplit hp hdiv).resolve_right hnxy, hr⟩

/-- Bradford's x ≤ ⌈p/2⌉ in integer form; if p ≡ 1 (mod 4) then 2x < p. -/
theorem ordered_bound {p x y z : Nat} (hp : IsPrime p)
    (w : Witness p x y z) (hxy : x ≤ y) (hyz : y ≤ z) :
    2*x ≤ p+1 ∧ (p%4 = 1 → 2*x < p) := by
  by_cases h4 : 4 < p
  · by_cases h : p < 2*x
    · obtain ⟨k,hk,_,hd,he⟩ := large_denominator hp h4 w hxy hyz h
      have hq : 0 < 4*k-1 := by omega
      have hpq := Nat.le_of_dvd hq hd
      have hineq : (4*k-1)*(2*x) ≤ p*(4*k) := by
        apply Nat.le_of_mul_le_mul_right (c := y) _ w.2.1
        calc
          _ = 2*((4*k-1)*(x*y)) := by ac_rfl
          _ ≤ 2*(p*k*(2*y)) := by
            rw [he]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ac_rfl
      have heq : p*(4*k) = (4*k-1)*p+p := by
        rw [Nat.mul_comm p, ← Nat.succ_mul]
        exact congrArg (· * p) (by omega)
      have hm : (4*k-1)*(2*x) ≤ (4*k-1)*(p+1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      refine ⟨Nat.le_of_mul_le_mul_left hm hq, ?_⟩
      intro hmod
      have hs : (4*k-1)*(2*x) < (4*k-1)*(p+1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have := Nat.lt_of_mul_lt_mul_left hs
      omega
    · omega
  · have hn := hp.1
    have hn4 : p ≠ 4 := by
      intro h
      subst p
      have := hp.2 2 (by decide)
      omega
    obtain ⟨hx,hy,hz,he⟩ := w
    have := leastDenominatorBounds (by omega : 0 < p) hx hy hz hxy (Nat.le_trans hxy hyz) he
    omega

theorem swap_last {p x y z : Nat} (w : Witness p x y z) : Witness p x z y := by
  obtain ⟨hx,hy,hz,he⟩ := w
  refine ⟨hx,hz,hy,?_⟩
  calc
    _ = 4*x*y*z := by ac_rfl
    _ = _ := he
    _ = _ := by ac_rfl

theorem swap_first {p x y z : Nat} (w : Witness p x y z) : Witness p y x z := by
  obtain ⟨hx,hy,hz,he⟩ := w
  refine ⟨hy,hx,hz,?_⟩
  calc
    _ = 4*x*y*z := by ac_rfl
    _ = _ := he
    _ = _ := by ac_rfl

/-- Bradford's bound only needs the first denominator to be the least. -/
theorem least_bound {p x y z : Nat} (hp : IsPrime p)
    (w : Witness p x y z) (hxy : x ≤ y) (hxz : x ≤ z) :
    2*x ≤ p+1 ∧ (p%4 = 1 → 2*x < p) := by
  by_cases h : y ≤ z
  · exact ordered_bound hp w hxy h
  · exact ordered_bound hp (swap_last w) hxz (by omega)

/-- Sort just the first denominator, preserving all original witnesses. -/
theorem exists_least {p : Nat} (h : Holds p) :
    ∃ x y z : Nat, Witness p x y z ∧ x ≤ y ∧ x ≤ z := by
  obtain ⟨x,y,z,w⟩ := h
  by_cases hmin : x ≤ y ∧ x ≤ z
  · exact ⟨x,y,z,w,hmin⟩
  by_cases hy : y ≤ z
  · exact ⟨y,x,z,swap_first w,by omega,hy⟩
  · exact ⟨z,x,y,swap_first (swap_last w),by omega,by omega⟩

/-- The integer factorization, prime-factor split, and natural witness
    are all interchangeable for this fixed first denominator. -/
theorem fixed_single {p x : Nat} (hp : IsPrime p) (h4 : 4 < p)
    (hl : p < 4*x) (hu : 4*x ≤ 3*p) :
    (∃ y z : Nat, Witness p x y z) ↔ Single p x := by
  have hb : 0 < p*x := Nat.mul_pos (by omega) (by omega)
  rw [← pair_iff_single hp h4 hl hu, ← intPair_iff_pair hb,
      Int.ofNat_sub (Nat.le_of_lt hl), Int.ofNat_mul, Int.ofNat_mul]
  have hx : 0 < x := by omega
  simp only [Witness, hx, true_and]
  exact natCompletion_iff_positiveFactors (by omega : 0 < p) hx hl

def SharpSearch (p : Nat) : Prop :=
  ∃ x : Nat, p < 4*x ∧ 2*x < p ∧ Single p x

theorem holds_iff_sharp {p : Nat} (hp : IsPrime p) (hmod : p%4 = 1) :
    Holds p ↔ SharpSearch p := by
  have h4 : 4 < p := by have := hp.1; omega
  constructor
  · intro h
    obtain ⟨x,y,z,w,hxy,hxz⟩ := exists_least h
    have hu := (least_bound hp w hxy hxz).2 hmod
    obtain ⟨hl,hu'⟩ := leastDenominatorBounds (by omega : 0 < p)
      w.1 w.2.1 w.2.2.1 hxy hxz w.2.2.2
    exact ⟨x,hl,hu,(fixed_single hp h4 hl hu').mp ⟨y,z,w⟩⟩
  · rintro ⟨x,hl,hu,h⟩
    exact ⟨x,(fixed_single hp h4 hl (by omega)).mpr h⟩

theorem hard_mod_four {p : Nat} (hard : p%9240 ∈ table9240) : p%4 = 1 := by
  rw [← table9240_correct, ← Reduction9240.residueList_correct] at hard
  have hs := hard.1
  unfold Reduction9240.Hard840 at hs
  omega

/-- Exact sharpened search: for the remaining primes p, it is enough
    and necessary to find a divisor witness with p/4 < x < p/2. -/
theorem full_iff_sharp :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → p % 9240 ∈ table9240 → SharpSearch p := by
  rw [Reduction9240.main, table9240_correct]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hard
  exact holds_iff_sharp hp (hard_mod_four hard)

/-- With p=4q+1, write x=q+t. The possible t form the exact interval
    1 ≤ t ≤ q; the modulus is 4t−1. No fixed cap on t is claimed. -/
def ShiftSearch (q : Nat) : Prop :=
  ∃ t : Nat, 1 ≤ t ∧ t ≤ q ∧
    ∃ d : Nat, 0 < d ∧ d ∣ (q+t)*(q+t) ∧
      ((4*t-1) ∣ d+(q+t) ∨ (4*t-1) ∣ 4*d+1)

theorem shift_iff (q : Nat) : SharpSearch (4*q+1) ↔ ShiftSearch q := by
  constructor
  · rintro ⟨x,hl,hu,h⟩
    refine ⟨x-q,by omega,by omega,?_⟩
    rw [show 4*(x-q)-1 = 4*x-(4*q+1) by omega, show q+(x-q) = x by omega]
    exact h
  · rintro ⟨t,hl,hu,h⟩
    refine ⟨q+t,by omega,by omega,?_⟩
    unfold Single
    rw [show 4*(q+t)-(4*q+1) = 4*t-1 by omega]
    exact h

theorem full_iff_shift :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → p % 9240 ∈ table9240 → ShiftSearch (p/4) := by
  rw [full_iff_sharp]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hard
  have hm := hard_mod_four hard
  rw [← shift_iff, show 4*(p/4)+1 = p by omega]

#print axioms large_denominator
#print axioms ordered_bound
#print axioms least_bound
#print axioms fixed_single
#print axioms holds_iff_sharp
#print axioms full_iff_sharp
#print axioms shift_iff
#print axioms full_iff_shift

end ES242.Sharp

