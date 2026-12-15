import Target

/-! # Reduction to the six square classes modulo 840

This file proves an equivalence, not the remaining prime cases. It uses
only the Lean standard library and the cross-multiplied statement in Target.
The split lemmas supply explicit positive integral denominators.
The final theorem reduces the original conjecture to primes in 34 distinct
residue classes modulo 9240; the number of classes is itself checked.
This recovers the residue restriction of Ionascu–Wilson (2011), Theorem 4,
not any stronger conjecture or bound on the least denominator.
Source: https://www.csm.ro/reviste/Revue_Mathematique/pdfs/2011/1/Ionascu.pdf
Lean 4.19.0: lean -o Target.olean Target.lean
             LEAN_PATH=. lean Reduction9240.lean
-/
namespace ES242.Reduction9240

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
      by_cases split : ∃ d < n, 2 ≤ d ∧ d ∣ n
      · rcases split with ⟨d, hd, h₂, k, eq⟩
        have hk0 : k ≠ 0 := by
          intro h
          rw [h, Nat.mul_zero] at eq
          omega
        have hs := ih d hd h₂
        rw [eq, Nat.mul_comm d k]
        exact scale (by omega) hs
      · apply primes
        refine ⟨hn, ?_⟩
        intro d hd
        have hle := Nat.le_of_dvd (show 0 < n by omega) hd
        have hd0 : d ≠ 0 := by
          intro h
          rcases hd with ⟨k, eq⟩
          rw [h, Nat.zero_mul] at eq
          omega
        by_cases hl : d < n
        · by_cases h₂ : 2 ≤ d
          · exact False.elim (split ⟨d, hl, h₂, hd⟩)
          · left; omega
        · right; omega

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

instance (n : Nat) : Decidable (Hard840 n) := by unfold Hard840; infer_instance

theorem collectResidues (n : Nat) (h24 : n%24=1)
    (h5 : n%5=1 ∨ n%5=4) (h7 : n%7=1 ∨ n%7=2 ∨ n%7=4) :
    Hard840 n := by
  have crt : n%840 + 840*(n/840 + 13*(n/24)) + 455 =
      840*(2*(n/5) + n/7) + 336*(n%5) + 120*(n%7) := by omega
  unfold Hard840
  clear h24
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
    · clear h50 h70 ho hp hn
      apply splitFirst (n:=n) (m:=5) (t:=(n+3)/20) (a:=3) (r:=2) <;> omega
    by_cases h53 : n%5=3
    · clear h50 h70 ho hp hn h52
      apply splitSecond (n:=n) (m:=5) (t:=(n+7)/20) (a:=7)
          (r:=3*((n+7)/20)-1) <;> omega
    by_cases h73 : n%7=3
    · clear h50 h70 ho hp hn h52 h53
      apply splitFirst (n:=n) (m:=(n+7)/4) (t:=1) (a:=7) (r:=(n+11)/28) <;> omega
    by_cases h75 : n%7=5
    · clear h50 h70 ho hp hn h52 h53 h73
      apply splitSecond (n:=n) (m:=(n+7)/8) (t:=2) (a:=7) (r:=(n+2)/7) <;> omega
    by_cases h76 : n%7=6
    · clear h50 h70 ho hp hn h52 h53 h73 h75
      apply splitSecond (n:=n) (m:=(n+7)/4) (t:=1) (a:=7) (r:=(n+1)/7) <;> omega
    apply False.elim
    apply ho
    apply collectResidues n h24
    · clear ho hp hn h24 h70 h73 h75 h76; omega
    · clear ho hp hn h24 h50 h52 h53; omega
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

/-- A more flexible split: for x=mtu, if a divides nm+t then
    y=nmur and z=tur work, where r=(nm+t)/a. -/
theorem splitThird {n a m t u r : Nat}
    (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (hu : 0 < u) (hr : 0 < r)
    (hshift : 4*(m*t*u) = n+a) (hs : n*m+t = a*r) : Holds n := by
  have hx := Nat.mul_pos (Nat.mul_pos hm ht) hu
  have hy := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hm) hu) hr
  have hz := Nat.mul_pos (Nat.mul_pos ht hu) hr
  apply splitResidual hx hy hz hshift
  calc
    a*(n*m*u*r)*(t*u*r) = n*(m*t*u)*(u*r*(a*r)) := by ac_rfl
    _ = n*(m*t*u)*(n*m*u*r + t*u*r) := by
      rw [← hs]
      simp only [Nat.mul_add]
      ac_rfl

/-- A refined sieve on the six classes, incorporating the prime 11.
    The two extra arithmetic progressions are as in Ionascu–Wilson (2011),
    equations (7) and (8). -/
def Hard9240 (n : Nat) : Prop :=
  Hard840 n ∧ n%11 ≠ 0 ∧ n%11 ≠ 7 ∧ n%11 ≠ 8 ∧ n%11 ≠ 10 ∧
  (n%5 = 4 → n%11 ≠ 2 ∧ n%11 ≠ 6) ∧ n%9240 ≠ 1201 ∧ n%9240 ≠ 6001

instance (n : Nat) : Decidable (Hard9240 n) := by unfold Hard9240; infer_instance

theorem outside9240 (n : Nat) (hp : IsPrime n) (ho : ¬ Hard9240 n) : Holds n := by
  by_cases h : Hard840 n
  · have hn := hp.1
    have h24 : n%24 = 1 := by unfold Hard840 at h; omega
    have h110 : n%11 ≠ 0 := by
      intro hm
      have := hp.2 11 (Nat.dvd_iff_mod_eq_zero.mpr hm)
      omega
    by_cases h117 : n%11 = 7
    · clear hp ho h hn h110
      apply splitSecond (n:=n) (m:=11) (t:=(n+15)/44) (a:=15)
          (r:=3*((n+15)/44)-1) <;> omega
    by_cases h118 : n%11 = 8
    · clear hp ho h hn h110 h117
      apply splitSecond (n:=n) (m:=(n+11)/12) (t:=3) (a:=11) (r:=(n+3)/11) <;> omega
    by_cases h1110 : n%11 = 10
    · clear hp ho h hn h110 h117 h118
      apply splitSecond (n:=n) (m:=(n+11)/4) (t:=1) (a:=11) (r:=(n+1)/11) <;> omega
    by_cases h112 : n%5 = 4 ∧ n%11 = 2
    · clear hp ho h hn h110 h117 h118 h1110
      apply splitFirst (n:=n) (m:=(n+11)/20) (t:=5) (a:=11) (r:=(n+31)/220) <;> omega
    by_cases h116 : n%5 = 4 ∧ n%11 = 6
    · clear hp ho h hn h110 h117 h118 h1110 h112
      apply splitSecond (n:=n) (m:=(n+11)/20) (t:=5) (a:=11) (r:=(n+5)/11) <;> omega
    by_cases h1201 : n%9240 = 1201
    · clear hp ho h hn h110 h117 h118 h1110 h112 h116 h24
      apply splitFirst (n:=n) (m:=154) (t:=15*(n/9240)+2) (a:=31) (r:=5) <;> omega
    by_cases h6001 : n%9240 = 6001
    · clear hp ho h hn h110 h117 h118 h1110 h112 h116 h24 h1201
      apply splitThird (n:=n) (m:=35) (t:=2*(3*(n/9240)+2)) (u:=11)
          (a:=159) (r:=2034*(n/9240)+1321) <;> omega
    exact False.elim (ho ⟨h, h110, h117, h118, h1110, fun h5 =>
      ⟨fun h2 => h112 ⟨h5,h2⟩, fun h6 => h116 ⟨h5,h6⟩⟩, h1201, h6001⟩)
  · exact outside840 n hp h

theorem iffPrime9240 : FullConjecture ↔
    ∀ p : Nat, IsPrime p → Hard9240 p → Holds p := by
  rw [primeReduction]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp
    by_cases hm : Hard9240 p
    · exact h p hp hm
    · exact outside9240 p hp hm

#print axioms outside9240
#print axioms iffPrime9240

/-- Generate all 11 translates of each of the six possible residues, then
    apply the extra sieving conditions. -/
def residueList : List Nat :=
  ((List.range 11).flatMap fun k =>
    [840*k+1, 840*k+121, 840*k+169, 840*k+289, 840*k+361, 840*k+529]).filter
      fun r => decide (Hard9240 r)

theorem residueList_correct (n : Nat) : Hard9240 n ↔ n%9240 ∈ residueList := by
  have he : Hard9240 (n%9240) ↔ Hard9240 n := by
    unfold Hard9240 Hard840
    rw [Nat.mod_mod_of_dvd n (show 840 ∣ 9240 by decide),
        Nat.mod_mod_of_dvd n (show 11 ∣ 9240 by decide),
        Nat.mod_mod_of_dvd n (show 5 ∣ 9240 by decide), Nat.mod_mod]
  unfold residueList
  rw [List.mem_filter, decide_eq_true_eq, he]
  constructor
  · intro h
    refine ⟨?_, h⟩
    apply List.mem_flatMap.mpr
    refine ⟨(n%9240)/840, List.mem_range.mpr (by omega), ?_⟩
    have hm := (he.mpr h).1
    unfold Hard840 at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact And.right

set_option maxRecDepth 4096 in
theorem residueList_size : residueList.length = 34 ∧ residueList.Nodup := by
  decide

theorem main :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → p%9240 ∈ residueList → Holds p := by
  simp only [← residueList_correct, iffPrime9240]

#print axioms residueList_size
#print axioms main
end ES242.Reduction9240
