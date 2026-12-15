import PAdicSplit

/-! # Denominators are never multiples of the square of the prime input

If p² divides x, cancelling p forces p to divide y or z. In the resulting
Type II equation 4cab = pab + (a+b)c, divisibility of a by p then forces
the same for b. But a ≥ p and b ≥ p are incompatible with this equation.
-/
namespace ES242

/-- At least one reduced denominator a,b is smaller than p. -/
theorem smallTypeIICoefficient {p a b c : Nat} (hp : 2 ≤ p) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (he : 4*c*(a*b) = p*(a*b) + (a+b)*c) :
    a < p ∨ b < p := by
  by_cases hpa : p ≤ a
  · by_cases hpb : p ≤ b
    · have ab := Nat.mul_pos ha hb
      have s := Nat.mul_pos (Nat.add_pos_left ha b) hc
      have up : p * ((a+b)*c) ≤ 2 * c * (a*b) := by
        calc
          _ = ((p*a) + (p*b))*c := by rw [← Nat.mul_add, Nat.mul_assoc]
          _ ≤ ((b*a) + (a*b))*c :=
            Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hpb)
              (Nat.mul_le_mul_right _ hpa))
          _ = _ := by rw [Nat.mul_comm b a, ← Nat.two_mul]; ac_rfl
      have gap : p < 4*c := by
        apply Nat.lt_of_not_ge
        intro h
        have := Nat.mul_le_mul_right (a*b) h
        omega
      have lower : a*b ≤ (a+b)*c := by
        have h := Nat.mul_le_mul_right (a*b) (show p+1 ≤ 4*c by omega)
        rw [Nat.add_mul, Nat.one_mul] at h
        omega
      have small : p ≤ 2*c :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left p lower) up) ab
      have stronger := Nat.mul_le_mul_right (a*b) (show p+2*c ≤ 4*c by omega)
      rw [Nat.add_mul] at stronger
      have last := Nat.mul_le_mul_right ((a+b)*c) hp
      omega
    · omega
  · omega

private theorem noSquareInPair {p a b c : Nat} (hp : IsPrime p)
    (h : Witness p (p*a) (p*b) c) (hda : p ∣ a) : False := by
  have pp : 0 < p := Nat.lt_of_succ_lt hp.1
  have ha := Nat.pos_of_mul_pos_left h.1
  have hb := Nat.pos_of_mul_pos_left h.2.1
  have hc := h.2.2.1
  have nc : ¬ p ∣ c := fun hd =>
    notDividesAll h ⟨Nat.dvd_mul_right _ _, Nat.dvd_mul_right _ _, hd⟩
  have he : 4*c*(a*b) = p*(a*b) + (a+b)*c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp pp)
    calc
      _ = 4*(p*a)*(p*b)*c := by ac_rfl
      _ = _ := h.2.2.2
      _ = _ := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  have hd : p ∣ 4*c*(a*b) :=
    Nat.dvd_trans hda (Nat.dvd_trans (Nat.dvd_mul_right a b) (Nat.dvd_mul_left _ _))
  rw [he] at hd
  have prod := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p (a*b))).mpr hd
  have sum := (hp.dvdProduct prod).resolve_right nc
  have hdb := (Nat.dvd_add_iff_right hda).mpr sum
  have := smallTypeIICoefficient hp.1 ha hb hc he
  have := Nat.le_of_dvd ha hda
  have := Nat.le_of_dvd hb hdb
  omega

theorem noPrimeSquareFirst {p x y z : Nat} (hp : IsPrime p) (h : Witness p x y z) :
    ¬ (p*p) ∣ x := by
  rintro ⟨d, rfl⟩
  rw [Nat.mul_assoc] at h
  have pp : 0 < p := Nat.lt_of_succ_lt hp.1
  have hc : p * (4*d*y*z) = (p*(p*d))*y + (p*(p*d))*z + y*z := by
    apply Nat.eq_of_mul_eq_mul_left pp
    exact (show p * (p * (4*d*y*z)) = 4*(p*(p*d))*y*z by ac_rfl).trans h.2.2.2
  have hd : p ∣ p * (4*d*y*z) := Nat.dvd_mul_right _ _
  rw [hc] at hd
  have first : p ∣ (p*(p*d))*y + (p*(p*d))*z := by
    rw [Nat.mul_assoc, Nat.mul_assoc p (p*d) z]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have yz := (Nat.dvd_add_iff_right first).mpr hd
  rcases hp.dvdProduct yz with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · exact noSquareInPair hp h (Nat.dvd_mul_right _ _)
  have swap : Witness p (p*(p*d)) (p*b) y := by
    refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
    calc
      _ = 4*(p*(p*d))*y*(p*b) := by ac_rfl
      _ = _ := h.2.2.2
      _ = _ := by ac_rfl
  exact noSquareInPair hp swap (Nat.dvd_mul_right _ _)

theorem noPrimeSquare {p x y z : Nat} (hp : IsPrime p) (h : Witness p x y z) :
    ¬ (p*p) ∣ x ∧ ¬ (p*p) ∣ y ∧ ¬ (p*p) ∣ z :=
  ⟨noPrimeSquareFirst hp h, noPrimeSquareFirst hp h.cyclic,
    noPrimeSquareFirst hp h.cyclic.cyclic⟩

#print axioms smallTypeIICoefficient
#print axioms noPrimeSquare
end ES242
