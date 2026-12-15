import Reduction

/-! # Exact denominator split for a prime input

For every positive witness (without a distinctness requirement) at a prime
input, exactly one or two of its three denominator positions are multiples
of the prime. No restriction to odd primes is needed. The only divisibility
ingredient is proved from the standard library's factor splitting theorem.
-/
namespace ES242

/-- Euclid's lemma for the elementary definition of primality in Reduction. -/
theorem IsPrime.dvdProduct {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp h
  rcases hp.2 u ⟨v, huv.symm⟩ with he | he
  · rw [he, Nat.one_mul] at huv
    exact Or.inr (huv ▸ hv)
  · exact Or.inl (he ▸ hu)

/-- For p = 2 the factor 4 cannot be cancelled modulo p. Instead the sum
of pair products is even, which excludes three odd denominators. -/
private theorem twoDividesSome {x y z : Nat} (h : Witness 2 x y z) :
    2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by
  obtain ⟨_, _, _, he⟩ := h
  rw [show 4 * x * y * z = 4 * (x * y * z) by ac_rfl] at he
  by_cases hx : 2 ∣ x
  · exact Or.inl hx
  by_cases hy : 2 ∣ y
  · exact Or.inr (Or.inl hy)
  by_cases hz : 2 ∣ z
  · exact Or.inr (Or.inr hz)
  have hodd {a b : Nat} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) : (a * b) % 2 = 1 := by
    rw [Nat.mul_mod, show a % 2 = 1 by omega, show b % 2 = 1 by omega]
  have hxy := hodd hx hy
  have hxz := hodd hx hz
  have hyz := hodd hy hz
  omega

theorem primeDividesSome {p x y z : Nat} (hp : IsPrime p) (h : Witness p x y z) :
    p ∣ x ∨ p ∣ y ∨ p ∣ z := by
  by_cases h2 : p = 2
  · subst p
    exact twoDividesSome h
  have hn : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.1
    omega
  have hd : p ∣ 4 * (x * (y * z)) := by
    rw [show 4 * (x * (y * z)) = 4 * x * y * z by ac_rfl, h.2.2.2]
    exact ⟨_, rfl⟩
  rcases hp.dvdProduct hd with h4 | hxyz
  · exact False.elim ((hp.dvdProduct (a := 2) (b := 2) h4).elim hn hn)
  exact (hp.dvdProduct hxyz).imp_right hp.dvdProduct

/-- Even at a composite input, one denominator must be strictly smaller
than the input: three terms of size at most 1/n cannot sum to 4/n. -/
theorem someDenominatorSmaller {n x y z : Nat} (h : Witness n x y z) :
    x < n ∨ y < n ∨ z < n := by
  obtain ⟨hx, hy, hz, he⟩ := h
  by_cases hnx : n ≤ x
  · by_cases hny : n ≤ y
    · by_cases hnz : n ≤ z
      · have hxy : n * (x * y) ≤ x * y * z := by
          apply Nat.le_trans (Nat.mul_le_mul_right _ hnz)
          exact Nat.le_of_eq (by ac_rfl)
        have hxz : n * (x * z) ≤ x * y * z := by
          apply Nat.le_trans (Nat.mul_le_mul_right _ hny)
          exact Nat.le_of_eq (by ac_rfl)
        have hyz : n * (y * z) ≤ x * y * z := by
          apply Nat.le_trans (Nat.mul_le_mul_right _ hnx)
          exact Nat.le_of_eq (by ac_rfl)
        rw [Nat.mul_add, Nat.mul_add, show 4 * x * y * z = 4 * (x * y * z) by ac_rfl] at he
        have := Nat.mul_pos (Nat.mul_pos hx hy) hz
        omega
      · omega
    · omega
  · omega

theorem notDividesAll {n x y z : Nat} (h : Witness n x y z) :
    ¬ (n ∣ x ∧ n ∣ y ∧ n ∣ z) := by
  rintro ⟨hx, hy, hz⟩
  have hnx := Nat.le_of_dvd h.1 hx
  have hny := Nat.le_of_dvd h.2.1 hy
  have hnz := Nat.le_of_dvd h.2.2.1 hz
  have := someDenominatorSmaller h
  omega

/-- Count positions rather than distinct values. -/
def divisiblePositions (p x y z : Nat) : Nat :=
  (if p ∣ x then 1 else 0) + (if p ∣ y then 1 else 0) + (if p ∣ z then 1 else 0)

theorem primeDenominatorSplit {p x y z : Nat} (hp : IsPrime p) (h : Witness p x y z) :
    divisiblePositions p x y z = 1 ∨ divisiblePositions p x y z = 2 := by
  have hs := primeDividesSome hp h
  have hn := notDividesAll h
  by_cases hx : p ∣ x <;> by_cases hy : p ∣ y <;> by_cases hz : p ∣ z <;>
    simp_all [divisiblePositions]

#print axioms IsPrime.dvdProduct
#print axioms primeDividesSome
#print axioms someDenominatorSmaller
#print axioms notDividesAll
#print axioms primeDenominatorSplit

end ES242

namespace ES242

theorem Witness.cyclic {p x y z : Nat} (h : Witness p x y z) :
    Witness p y z x := by
  refine ⟨h.2.1, h.2.2.1, h.1, ?_⟩
  calc
    _ = 4 * x * y * z := by ac_rfl
    _ = _ := h.2.2.2
    _ = _ := by ac_rfl

def OneMultiple (p : Nat) : Prop :=
  ∃ a b c : Nat, Witness p (p * a) b c ∧ ¬ p ∣ b ∧ ¬ p ∣ c

/-- The two existential alternatives can both hold for the same prime,
but each concrete triple is of exactly one type. The second alternative
is spelled out to avoid dependency on a separate Type II development. -/
theorem holds_iff_one_or_two {p : Nat} (hp : IsPrime p) :
    Holds p ↔ OneMultiple p ∨ (∃ x y z : Nat, Witness p x (p * y) (p * z)) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have one {u v w : Nat} (s : Witness p u v w) (hu : p ∣ u)
        (hv : ¬ p ∣ v) (hw : ¬ p ∣ w) : OneMultiple p := by
      rcases hu with ⟨a, rfl⟩
      exact ⟨a, v, w, s, hv, hw⟩
    have two {u v w : Nat} (s : Witness p u v w) (hv : p ∣ v) (hw : p ∣ w) :
        ∃ a b c : Nat, Witness p a (p * b) (p * c) := by
      rcases hv with ⟨b, rfl⟩
      rcases hw with ⟨c, rfl⟩
      exact ⟨u, b, c, s⟩
    by_cases hx : p ∣ x
    · by_cases hy : p ∣ y
      · exact Or.inr (two h.cyclic.cyclic hx hy)
      by_cases hz : p ∣ z
      · exact Or.inr (two h.cyclic hz hx)
      exact Or.inl (one h hx hy hz)
    by_cases hy : p ∣ y
    · by_cases hz : p ∣ z
      · exact Or.inr (two h hy hz)
      exact Or.inl (one h.cyclic hy hz hx)
    exact Or.inl (one h.cyclic.cyclic (((primeDividesSome hp h).resolve_left hx).resolve_left hy) hx hy)
  · rintro (⟨a, b, c, h, _, _⟩ | ⟨a, b, c, h⟩) <;> exact ⟨_, _, _, h⟩

/-- Cancel p and isolate the extra term from the first denominator. -/
private theorem cancelSingle {p a b c : Nat} (hp : 0 < p) :
    4 * (p*a) * b * c = p * (p*a*b + p*a*c + b*c) ↔
    4 * a * (b*c) = p * (a * (b+c)) + b*c := by
  rw [show 4 * (p*a) * b * c = p * (4 * a * (b*c)) by ac_rfl,
      show p*a*b + p*a*c = p * (a * (b+c)) by simp only [Nat.mul_add]; ac_rfl]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp, congrArg (p * ·)⟩

/-- An exact Type I criterion, equivalent to looking for a split of q/a
as 1/b + 1/c, where 4a = pq + 1 and p divides neither b nor c. -/
theorem oneMultiple_iff_reciprocal {p : Nat} (hp : IsPrime p) :
    OneMultiple p ↔ ∃ a b c q : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < q ∧
      ¬ p ∣ b ∧ ¬ p ∣ c ∧ 4 * a = p * q + 1 ∧ q * (b*c) = a * (b+c) := by
  have pp : 0 < p := Nat.lt_of_succ_lt hp.1
  constructor
  · rintro ⟨a,b,c,⟨hpa,hb,hc,he⟩,nb,nc⟩
    have ha := Nat.pos_of_mul_pos_left hpa
    have aux := (cancelSingle pp).mp he
    have idem : (4*a-1) * (b*c) = p * (a*(b+c)) := by
      have h1 := congrArg (· * (b*c)) (show 4*a-1+1 = 4*a by omega)
      dsimp only at h1
      rw [Nat.add_mul, Nat.one_mul, aux] at h1
      exact Nat.add_right_cancel h1
    have hd : p ∣ (4*a-1) := by
      rcases hp.dvdProduct (show p ∣ (4*a-1) * (b*c) from ⟨_,idem⟩) with hd | hd
      · exact hd
      exact False.elim ((hp.dvdProduct hd).elim nb nc)
    obtain ⟨q,hq⟩ := hd
    have pq : 0 < p*q := by omega
    refine ⟨a,b,c,q,ha,hb,hc,Nat.pos_of_mul_pos_left pq,nb,nc,by omega,?_⟩
    rw [hq, Nat.mul_assoc] at idem
    exact Nat.eq_of_mul_eq_mul_left pp idem
  · rintro ⟨a,b,c,q,ha,hb,hc,_,nb,nc,eq,split⟩
    refine ⟨a,b,c,⟨Nat.mul_pos pp ha,hb,hc,(cancelSingle pp).mpr ?_⟩,nb,nc⟩
    rw [eq,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,split]

#print axioms holds_iff_one_or_two
#print axioms oneMultiple_iff_reciprocal
end ES242
