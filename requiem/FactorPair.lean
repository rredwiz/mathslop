import Std

/-! Exact integer factor-pair criterion for the Erdős–Straus equation.
    No integer division is used. The positive-integer hypotheses for an
    actual Egyptian fraction are distinct from these polynomial identities. -/
namespace ES242

/-- After clearing denominators in a/b = 1/y + 1/z, factor the residual.
    The converse needs a ≠ 0 because it cancels a common factor of a. -/
theorem residual_iff_factorPair (a b y z : Int) (ha : a ≠ 0) :
    a * y * z = b * (y + z) ↔ (a * y - b) * (a * z - b) = b * b := by
  rw [← Int.mul_eq_mul_left_iff ha]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Take a = 4x − n and b = nx, with no need to reduce a/b. -/
theorem erdosStraus_iff_factorPair (n x y z : Int) (h : 4*x ≠ n) :
    4*x*y*z = n*(x*y+x*z+y*z) ↔
    ((4*x-n)*y-n*x)*((4*x-n)*z-n*x) = (n*x)*(n*x) := by
  have ha : 4*x-n ≠ 0 := by omega
  rw [← residual_iff_factorPair _ _ _ _ ha]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

#print axioms residual_iff_factorPair
#print axioms erdosStraus_iff_factorPair

private theorem leftPos {u v : Int} (h : 0 < u*v) (hv : 0 < v) : 0 < u := by
  by_cases hu : 0 < u
  · exact hu
  · have h' := Int.mul_nonpos_of_nonpos_of_nonneg (show u ≤ 0 by omega) (show 0 ≤ v by omega)
    omega

/-- The necessary divisor pair is positive. The two divisibilities are
    the congruences u, v ≡ −b (mod a). No coprimality assumption is needed. -/
theorem residual_iff_positiveFactors {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    (∃ y z : Int, 0 < y ∧ 0 < z ∧ a*y*z = b*(y+z)) ↔
    (∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = b*b ∧ a ∣ u+b ∧ a ∣ v+b) := by
  have hne : a ≠ 0 := by omega
  constructor
  · rintro ⟨y, z, hy, hz, he⟩
    have hpos1 : 0 < (a*y-b)*z := by
      rw [Int.sub_mul, he, Int.mul_add]
      have := Int.mul_pos hb hy
      omega
    have hpos2 : 0 < (a*z-b)*y := by
      rw [Int.sub_mul, show a*z*y = a*y*z by ac_rfl, he, Int.mul_add]
      have := Int.mul_pos hb hz
      omega
    refine ⟨a*y-b, a*z-b, leftPos hpos1 hz, leftPos hpos2 hy,
      (residual_iff_factorPair a b y z hne).mp he, ⟨y, ?_⟩, ⟨z, ?_⟩⟩ <;> omega
  · rintro ⟨u, v, hu, hv, he, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have py : 0 < y*a := by rw [Int.mul_comm, ← hy]; omega
    have pz : 0 < z*a := by rw [Int.mul_comm, ← hz]; omega
    refine ⟨y, z, leftPos py ha, leftPos pz ha, (residual_iff_factorPair a b y z hne).mpr ?_⟩
    rw [show a*y-b = u by omega, show a*z-b = v by omega]
    exact he

/-- Exact test for a fixed first positive denominator x > n/4.
    The existential is over the positive factors of (n*x)^2. -/
theorem completion_iff_positiveFactors {n x : Int} (hn : 0 < n) (hx : 0 < x)
    (h : n < 4*x) :
    (∃ y z : Int, 0 < y ∧ 0 < z ∧ 4*x*y*z = n*(x*y+x*z+y*z)) ↔
    (∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = (n*x)*(n*x) ∧
      (4*x-n) ∣ u+n*x ∧ (4*x-n) ∣ v+n*x) := by
  have ha : 0 < 4*x-n := by omega
  rw [← residual_iff_positiveFactors ha (Int.mul_pos hn hx)]
  have e (y z : Int) : 4*x*y*z = n*(x*y+x*z+y*z) ↔ (4*x-n)*y*z = n*x*(y+z) := by
    exact (erdosStraus_iff_factorPair n x y z (by omega)).trans
      (residual_iff_factorPair (4*x-n) (n*x) y z (by omega)).symm
  simp only [e]

#print axioms residual_iff_positiveFactors
#print axioms completion_iff_positiveFactors

/-- Same test with the original variables quantified over natural numbers. -/
theorem natCompletion_iff_positiveFactors {n x : Nat} (hn : 0 < n) (hx : 0 < x)
    (h : n < 4*x) :
    (∃ y z : Nat, 0 < y ∧ 0 < z ∧ 4*x*y*z = n*(x*y+x*z+y*z)) ↔
    (∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = (↑n*↑x)*(↑n*↑x) ∧
      (4*(x : Int)-(n : Int)) ∣ u+↑n*↑x ∧ (4*(x : Int)-(n : Int)) ∣ v+↑n*↑x) := by
  have hi : (n : Int) < 4 * (x : Int) := by omega
  rw [← completion_iff_positiveFactors (Int.ofNat_pos.mpr hn) (Int.ofNat_pos.mpr hx) hi]
  have transfer (y z : Nat) :
      4*x*y*z = n*(x*y+x*z+y*z) ↔
      4*(x : Int)*↑y*↑z = ↑n*(↑x*↑y+↑x*↑z+↑y*↑z) := by
    rw [← Int.ofNat_inj]
    simp only [Int.ofNat_mul, Int.ofNat_add]
    rfl
  constructor
  · rintro ⟨y, z, hy, hz, he⟩
    exact ⟨y, z, Int.ofNat_pos.mpr hy, Int.ofNat_pos.mpr hz, (transfer y z).mp he⟩
  · rintro ⟨y, z, hy, hz, he⟩
    refine ⟨y.toNat, z.toNat, by omega, by omega, (transfer _ _).mpr ?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ y), Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    exact he

#print axioms natCompletion_iff_positiveFactors

/-- For a least denominator x, only n < 4x ≤ 3n needs to be searched. -/
theorem leastDenominatorBounds {n x y z : Nat} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hxy : x ≤ y) (hxz : x ≤ z)
    (he : 4*x*y*z = n*(x*y+x*z+y*z)) :
    n < 4*x ∧ 4*x ≤ 3*n := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := y*z)
    rw [← Nat.mul_assoc (4*x) y z, he]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left
      (show 0 < x*y+x*z by have := Nat.mul_pos hx hy; omega)) hn
  · apply Nat.le_of_mul_le_mul_right (c := y*z) _ (Nat.mul_pos hy hz)
    rw [← Nat.mul_assoc (4*x) y z, he, show 3*n*(y*z) = n*(3*(y*z)) by ac_rfl]
    apply Nat.mul_le_mul_left
    have h1 : x*y ≤ y*z := by rw [Nat.mul_comm x y]; exact Nat.mul_le_mul_left y hxz
    have h2 : x*z ≤ y*z := Nat.mul_le_mul_right z hxy
    omega

/-- For a fixed n, the denominator x and the two positive factors in the
    right side range over finite sets. This is a reduction, not a proof
    that one such triple exists for each n. -/
theorem erdosStraus_iff_boundedFactors {n : Nat} (hn : 0 < n) :
    (∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = n*(x*y+x*z+y*z)) ↔
    (∃ x : Nat, n < 4*x ∧ 4*x ≤ 3*n ∧
      ∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = (↑n*↑x)*(↑n*↑x) ∧
        (4*(x : Int)-(n : Int)) ∣ u+↑n*↑x ∧ (4*(x : Int)-(n : Int)) ∣ v+↑n*↑x) := by
  constructor
  · suffices ho : (∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = n*(x*y+x*z+y*z)) →
        (∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ x ≤ z ∧
          4*x*y*z = n*(x*y+x*z+y*z)) by
      intro ht
      obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,he⟩ := ho ht
      obtain ⟨lo,hi⟩ := leastDenominatorBounds hn hx hy hz hxy hxz he
      exact ⟨x,lo,hi,(natCompletion_iff_positiveFactors hn hx lo).mp ⟨y,z,hy,hz,he⟩⟩
    rintro ⟨x,y,z,hx,hy,hz,he⟩
    by_cases h : x ≤ y ∧ x ≤ z
    · exact ⟨x,y,z,hx,hy,hz,h.1,h.2,he⟩
    by_cases h' : y ≤ z
    · refine ⟨y,x,z,hy,hx,hz,by omega,h',?_⟩
      calc
        _ = 4*x*y*z := by ac_rfl
        _ = _ := he
        _ = _ := by ac_rfl
    · refine ⟨z,x,y,hz,hx,hy,by omega,by omega,?_⟩
      calc
        _ = 4*x*y*z := by ac_rfl
        _ = _ := he
        _ = _ := by ac_rfl
  · rintro ⟨x,lo,_,hp⟩
    have hx : 0 < x := by omega
    obtain ⟨y,z,hy,hz,he⟩ := (natCompletion_iff_positiveFactors hn hx lo).mpr hp
    exact ⟨x,y,z,hx,hy,hz,he⟩

#print axioms leastDenominatorBounds
#print axioms erdosStraus_iff_boundedFactors
end ES242
