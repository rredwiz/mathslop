import Goal9240

/-!
# The single-divisor form of the two factor channels

This file does not solve Erdős–Straus. It proves the equivalence of that
conjecture to a uniform divisor-existence statement on the 34 prime classes.
Compare Bradford, *Elemental Patterns from the Erdős Straus Conjecture*
(2024), https://arxiv.org/abs/2403.16047. Here the interval for x is the
one in FactorPair.lean, and either divisor of a complementary pair may be
chosen; no uniqueness or sharper denominator bound is asserted.
-/
namespace ES242.Channels

/-- All divisions below are exact divisibilities in the naturals. -/
def Single (p x : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ∣ x*x ∧ ((4*x-p) ∣ d+x ∨ (4*x-p) ∣ 4*d+1)

def Pair (a b : Nat) : Prop :=
  ∃ u v : Nat, u*v = b*b ∧ a ∣ u+b ∧ a ∣ v+b

/-- Natural-number cancellation modulo a, derived from Std's gcd API. -/
theorem cancel {a k : Nat} (h : Nat.gcd a k = 1) (n : Nat) :
    a ∣ k*n ↔ a ∣ n := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul, h, Nat.one_mul]

theorem primeCoprime {p x : Nat} (hp : IsPrime p) (h : ¬ p ∣ x) :
    Nat.gcd p x = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p x) with hg | hg
  · exact hg
  · exact False.elim (h (hg ▸ Nat.gcd_dvd_right p x))

theorem primeSplit {p x y : Nat} (hp : IsPrime p) (h : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  by_cases hd : p ∣ x
  · exact Or.inl hd
  · exact Or.inr ((cancel (primeCoprime hp hd) _).mp h)

/-- The range ensures 0 < x < p, so (4x-p) is coprime to x and p. -/
theorem gcdFacts {p x : Nat} (hp : IsPrime p) (h4 : 4 < p)
    (hl : p < 4*x) (hu : 4*x ≤ 3*p) :
    Nat.gcd (4*x-p) p = 1 ∧ Nat.gcd (4*x-p) x = 1 := by
  have hpx : Nat.gcd p x = 1 := primeCoprime hp fun h => by
    have := Nat.le_of_dvd (by omega : 0 < x) h
    omega
  have hp4 : Nat.gcd p 4 = 1 := primeCoprime hp fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega
  constructor
  · rw [Nat.gcd_sub_self_left (Nat.le_of_lt hl), Nat.gcd_comm,
        Nat.gcd_mul_right_right_of_gcd_eq_one hp4, hpx]
  · exact (Nat.gcd_mul_right_sub_left (Nat.le_of_lt hl)).trans hpx

/-- If uv=b² then v(u+b)=b(v+b). Coprimality makes the second
    congruence automatic; neither a prime nor a cancellation is assumed. -/
theorem otherFactor {a b u v : Nat} (hg : Nat.gcd a b = 1)
    (he : u*v = b*b) (hd : a ∣ u+b) : a ∣ v+b := by
  apply (cancel hg _).mp
  have h := Nat.dvd_mul_right_of_dvd hd v
  rw [Nat.add_mul, he, Nat.add_comm, ← Nat.mul_add] at h
  exact h

/-- Convert the p² channel into the test 4d+1 ≡ 0 (mod 4x-p). -/
theorem secondTest {p x : Nat} (hl : p < 4*x)
    (hg : Nat.gcd (4*x-p) x = 1) (d : Nat) :
    (4*x-p) ∣ p*d+x ↔ (4*x-p) ∣ 4*d+1 := by
  rw [Nat.dvd_add_iff_right (Nat.dvd_mul_right (4*x-p) d),
      ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hl),
      show 4*x*d+x = x*(4*d+1) by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 4 x, Nat.mul_assoc],
      cancel hg]

/-- After choosing a factor divisible by p, decide which side contains
    the second p. This handles either ordering of the original factors. -/
theorem extract {p x u v : Nat} (hp : IsPrime p) (h4 : 4 < p)
    (hl : p < 4*x) (hu : 4*x ≤ 3*p) (he : u*v = (p*x)*(p*x))
    (hd : (4*x-p) ∣ u+p*x) (hdp : p ∣ u) : Single p x := by
  obtain ⟨ha, hx⟩ := gcdFacts hp h4 hl hu
  have px : 0 < x := by omega
  have pp : 0 < p := by omega
  obtain ⟨t, rfl⟩ := hdp
  have ht : t*v = p*(x*x) := by
    apply Nat.eq_of_mul_eq_mul_left pp
    rw [← Nat.mul_assoc, he]
    ac_rfl
  rw [← Nat.mul_add, cancel ha] at hd
  rcases primeSplit hp (show p ∣ t*v by rw [ht]; exact Nat.dvd_mul_right _ _) with ht' | hv'
  · obtain ⟨d, rfl⟩ := ht'
    have hde : d ∣ x*x := by
      refine ⟨v, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left pp
      rw [← ht, Nat.mul_assoc]
    exact ⟨d, Nat.pos_of_dvd_of_pos hde (Nat.mul_pos px px), hde,
           Or.inr ((secondTest hl hx d).mp hd)⟩
  · obtain ⟨e, rfl⟩ := hv'
    have hte : t ∣ x*x := by
      refine ⟨e, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left pp
      rw [← ht]
      ac_rfl
    exact ⟨t, Nat.pos_of_dvd_of_pos hte (Nat.mul_pos px px), hte, Or.inl hd⟩

theorem pair_iff_single {p x : Nat} (hp : IsPrime p) (h4 : 4 < p)
    (hl : p < 4*x) (hu : 4*x ≤ 3*p) :
    Pair (4*x-p) (p*x) ↔ Single p x := by
  constructor
  · rintro ⟨u, v, he, hd, hd'⟩
    have hpv : p ∣ u*v := by
      rw [he]
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
    rcases primeSplit hp hpv with h | h
    · exact extract hp h4 hl hu he hd h
    · exact extract hp h4 hl hu ((Nat.mul_comm v u).trans he) hd' h
  · rintro ⟨d, _, ⟨e, he⟩, h⟩
    obtain ⟨ha, hx⟩ := gcdFacts hp h4 hl hu
    have hg : Nat.gcd (4*x-p) (p*x) = 1 :=
      (Nat.gcd_mul_right_right_of_gcd_eq_one ha).trans hx
    have eq : (p*x)*(p*x) = p*p*(d*e) := by rw [← he]; ac_rfl
    rcases h with h | h
    · have heq : (p*d)*(p*e) = (p*x)*(p*x) := by rw [eq]; ac_rfl
      have hd : (4*x-p) ∣ p*d+p*x := by rw [← Nat.mul_add, cancel ha]; exact h
      exact ⟨p*d, p*e, heq, hd, otherFactor hg heq hd⟩
    · have heq : p*(p*d)*e = (p*x)*(p*x) := by rw [eq]; ac_rfl
      have hd : (4*x-p) ∣ p*(p*d)+p*x := by
        rw [← Nat.mul_add, cancel ha, secondTest hl hx]
        exact h
      exact ⟨p*(p*d), e, heq, hd, otherFactor hg heq hd⟩

/-- Transfer between the original positive integer factors and natural ones.
    In the reverse direction b > 0 alone rules out zero factors. -/
theorem intPair_iff_pair {a b : Nat} (hb : 0 < b) :
    (∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = (↑b : Int)*↑b ∧
      (↑a : Int) ∣ u+↑b ∧ (↑a : Int) ∣ v+↑b) ↔ Pair a b := by
  have cast (u v : Nat) :
      (((u : Int)*↑v = (↑b : Int)*↑b) ∧ (↑a : Int) ∣ ↑u+↑b ∧ (↑a : Int) ∣ ↑v+↑b) ↔
      (u*v = b*b ∧ a ∣ u+b ∧ a ∣ v+b) := by
    simp only [← Int.ofNat_mul, ← Int.ofNat_add, Int.ofNat_inj, Int.ofNat_dvd]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨u.toNat, v.toNat, (cast _ _).mp ?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ u), Int.toNat_of_nonneg (by omega : 0 ≤ v)]
    exact h
  · rintro ⟨u, v, he, hd, hd'⟩
    have hp : 0 < u*v := by rw [he]; exact Nat.mul_pos hb hb
    have hu := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_right u v) hp
    have hv := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left v u) hp
    exact ⟨↑u, ↑v, Int.ofNat_pos.mpr hu, Int.ofNat_pos.mpr hv, (cast u v).mpr ⟨he,hd,hd'⟩⟩

/-- All natural subtractions are justified by the strict lower bound on x. -/
theorem bounded_iff_single {p : Nat} (hp : IsPrime p) (h4 : 4 < p) :
    BoundedFactors p ↔ ∃ x : Nat, p < 4*x ∧ 4*x ≤ 3*p ∧ Single p x := by
  unfold BoundedFactors
  apply exists_congr
  intro x
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro hu
  have hb : 0 < p*x := Nat.mul_pos (by omega) (by omega)
  rw [← pair_iff_single hp h4 hl hu, ← intPair_iff_pair hb,
      Int.ofNat_sub (Nat.le_of_lt hl), Int.ofNat_mul, Int.ofNat_mul]
  rfl

/-- All prime inputs to the final target are > 4; no small prime is dropped. -/
theorem hard_gt_four {p : Nat} (hp : IsPrime p) (hard : p%9240 ∈ table9240) :
    4 < p := by
  rw [← table9240_correct, ← Reduction9240.residueList_correct] at hard
  have hs := hard.1
  unfold Reduction9240.Hard840 at hs
  have := hp.1
  omega

/-- Exact remaining target. Neither side is asserted unconditionally. -/
theorem full_iff_single :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → p % 9240 ∈ table9240 →
      ∃ x : Nat, p < 4*x ∧ 4*x ≤ 3*p ∧ Single p x := by
  rw [full_iff_hardPrimeFactors9240]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hard
  exact bounded_iff_single hp (hard_gt_four hp hard)

#print axioms pair_iff_single
#print axioms intPair_iff_pair
#print axioms bounded_iff_single
#print axioms hard_gt_four
#print axioms full_iff_single

end ES242.Channels

