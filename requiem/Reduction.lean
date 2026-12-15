import Target

/-! # Reduction to the six square classes modulo 840

This file proves an equivalence, not the remaining prime cases. It uses
only the Lean standard library and the cross-multiplied statement in Target.
The two split lemmas supply explicit positive integral denominators.
-/
namespace ES242

/-- Usual primality on the natural numbers, stated without a Mathlib dependency. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A proof on the prime numbers propagates to all n ≥ 2. -/
theorem primeReduction :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → Holds p := by
  constructor
  · exact fun h p hp => h p hp.1
  · intro primes n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hp : IsPrime n
      · exact primes n hp
      have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro habs
        apply hp
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases h : d = 1
        · exact Or.inl h
        · right
          exact Classical.byContradiction fun h' => habs ⟨d, hd, h, h'⟩
      rcases hex with ⟨d, hd, h1, hne⟩
      have hle := Nat.le_of_dvd (show 0 < n by omega) hd
      rcases hd with ⟨k, eq⟩
      have hd0 : d ≠ 0 := by
        intro h
        rw [h, Nat.zero_mul] at eq
        omega
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, Nat.mul_zero] at eq
        omega
      have hs := ih d (by omega) (by omega)
      rw [eq, Nat.mul_comm d k]
      exact scale (by omega) hs

/-- After choosing x with 4x=n+a, it suffices to split a/(nx). -/
theorem splitResidual {n x y z a : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hshift : 4*x = n+a) (hrem : a*y*z = n*x*(y+z)) : Holds n := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [hshift, Nat.add_mul, Nat.add_mul, hrem]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- For x=mt, if a divides m+1 then y=ntr and z=nxr work, r=(m+1)/a. -/
theorem splitFirst {n a m t r : Nat}
    (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (hr : 0 < r)
    (hshift : 4*(m*t) = n+a) (hs : m+1 = a*r) : Holds n := by
  have hx := Nat.mul_pos hm ht
  have hy := Nat.mul_pos (Nat.mul_pos hn ht) hr
  have hz := Nat.mul_pos (Nat.mul_pos hn hx) hr
  apply splitResidual hx hy hz hshift
  calc
    a*(n*t*r)*(n*(m*t)*r) = n*(m*t)*((n*t*r)*(a*r)) := by ac_rfl
    _ = n*(m*t)*(n*t*r + n*(m*t)*r) := by
      rw [← hs]
      simp only [Nat.mul_add, Nat.mul_one]
      ac_rfl

/-- For x=mt, if a divides n+t then y=xr and z=nmr work, r=(n+t)/a. -/
theorem splitSecond {n a m t r : Nat}
    (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (hr : 0 < r)
    (hshift : 4*(m*t) = n+a) (hs : n+t = a*r) : Holds n := by
  have hx := Nat.mul_pos hm ht
  have hy := Nat.mul_pos hx hr
  have hz := Nat.mul_pos (Nat.mul_pos hn hm) hr
  apply splitResidual hx hy hz hshift
  calc
    a*(m*t*r)*(n*m*r) = n*(m*t)*(m*r*(a*r)) := by ac_rfl
    _ = n*(m*t)*(m*t*r + n*m*r) := by
      rw [← hs]
      simp only [Nat.mul_add]
      ac_rfl

/-- The six unit squares modulo 840, encoded by their representatives. -/
def Hard840 (n : Nat) : Prop :=
  n%840 = 1 ∨ n%840 = 121 ∨ n%840 = 169 ∨ n%840 = 289 ∨
  n%840 = 361 ∨ n%840 = 529

theorem collectResidues (n : Nat) (h24 : n%24=1)
    (h5 : n%5=1 ∨ n%5=4) (h7 : n%7=1 ∨ n%7=2 ∨ n%7=4) :
    Hard840 n := by
  unfold Hard840
  rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> omega

/-- All primes outside the six classes have explicit Egyptian fractions. -/
theorem outside840 (n : Nat) (hp : IsPrime n) (ho : ¬ Hard840 n) : Holds n := by
  have hn := hp.1
  by_cases h24 : n%24=1
  · have h50 : n%5 ≠ 0 := by
      intro h
      have := hp.2 5 (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    have h70 : n%7 ≠ 0 := by
      intro h
      have := hp.2 7 (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    by_cases h52 : n%5=2
    · apply splitFirst (n:=n) (m:=5) (t:=(n+3)/20) (a:=3) (r:=2) <;> omega
    by_cases h53 : n%5=3
    · apply splitSecond (n:=n) (m:=5) (t:=(n+7)/20) (a:=7)
          (r:=3*((n+7)/20)-1) <;> omega
    by_cases h73 : n%7=3
    · apply splitFirst (n:=n) (m:=(n+7)/4) (t:=1) (a:=7) (r:=(n+11)/28) <;> omega
    by_cases h75 : n%7=5
    · apply splitSecond (n:=n) (m:=(n+7)/8) (t:=2) (a:=7) (r:=(n+2)/7) <;> omega
    by_cases h76 : n%7=6
    · apply splitSecond (n:=n) (m:=(n+7)/4) (t:=1) (a:=7) (r:=(n+1)/7) <;> omega
    exact False.elim (ho (collectResidues n h24 (by omega) (by omega)))
  · exact outsideResidueOne n hn h24

theorem iffPrime840 : FullConjecture ↔
    ∀ p : Nat, IsPrime p → Hard840 p → Holds p := by
  rw [primeReduction]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp
    by_cases hm : Hard840 p
    · exact h p hp hm
    · exact outside840 p hp hm

#print axioms primeReduction
#print axioms outside840
#print axioms iffPrime840
end ES242
