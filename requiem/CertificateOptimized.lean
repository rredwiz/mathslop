import Std

/-!
A kernel-checkable certificate for the exact smallest possible first
denominator of a particular three-term unit-fraction decomposition.
No external tactics, native_decide, postulates, or Mathlib are needed.
The numbers proposed by factorization and search are checked below.
-/
namespace ESCertificate

def target : Nat := 119945383009

/-- With positive denominators, clearing the denominators of
    4/n = 1/x + 1/y + 1/z gives this natural-number equation. -/
def Solution (n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = n*(x*y+x*z+y*z)

/-- An exact witness on attempt 28. -/
theorem witness :
    Solution target 29986345780 33156219154073968760 1426197253135369860280 := by
  unfold Solution target
  decide +kernel

theorem exactOffset : (target+3)/4 + 27 = 29986345780 := by decide +kernel

/-- The residue filter: any decomposition forces a divisor u of
    (n x)^2 with u + n x divisible by 4 x - n. -/
theorem necessary {n x y z : Nat} (h : Solution n x y z) :
    ∃ u : Nat, u ∣ (n*x)*(n*x) ∧ (u+n*x) % (4*x-n) = 0 := by
  obtain ⟨hx, hy, hz, he⟩ := h
  let b := n*x
  let a := 4*x-n
  have rel : a*y*z = b*y+b*z := by
    dsimp [a, b]
    rw [Nat.sub_mul, Nat.sub_mul, he, Nat.mul_add, Nat.mul_assoc n y z, Nat.add_sub_cancel_right]
    rw [Nat.mul_add, Nat.mul_assoc n x y, Nat.mul_assoc n x z]
  have hle : b ≤ a*y :=
    Nat.le_of_mul_le_mul_right (by rw [rel]; exact Nat.le_add_left _ _) hz
  let u := a*y-b
  have hu : u*z = b*y := by
    dsimp [u]
    rw [Nat.sub_mul, rel, Nat.add_sub_cancel]
  have dvd : u ∣ b*y := hu ▸ Nat.dvd_mul_right u z
  have dvd' : u ∣ b*(a*y) := by
    rw [Nat.mul_left_comm]
    exact Nat.dvd_trans dvd (Nat.dvd_mul_left (b*y) a)
  refine ⟨u, ?_, ?_⟩
  · have hd := Nat.dvd_sub dvd' (Nat.dvd_mul_left u b)
    rw [← Nat.mul_sub, show a*y-u = b from Nat.sub_sub_self hle] at hd
    exact hd
  · change (a*y-b+b) % a = 0
    rw [Nat.sub_add_cancel hle, Nat.mul_mod_right]

/-- The least possible x is strictly greater than n/4. -/
theorem lowerBound {n x y z : Nat} (hn : 0 < n) (h : Solution n x y z) :
    n < 4*x := by
  obtain ⟨hx, hy, hz, he⟩ := h
  have hp := Nat.mul_pos hn (Nat.add_pos_left (Nat.mul_pos hx hy) (x*z))
  apply Nat.lt_of_mul_lt_mul_right (a := y)
  apply Nat.lt_of_mul_lt_mul_right (a := z)
  rw [he, Nat.mul_add, Nat.mul_assoc n y z]
  exact Nat.lt_add_of_pos_left hp

/-- Every divisor is either trivial or the whole number. -/
def Atomic (n : Nat) : Prop := ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Test a binary block of 2^depth consecutive candidate divisors. -/
def trial (n lo : Nat) : Nat → Bool
  | 0 => (n % lo != 0)
  | depth+1 => trial n lo depth && trial n (lo+2^depth) depth

def Avoid (n lo hi : Nat) : Prop :=
  ∀ d : Nat, lo ≤ d → d < hi → d ∣ n → False

theorem trial_sound {n lo depth : Nat} (h : trial n lo depth = true) :
    Avoid n lo (lo+2^depth) := by
  induction depth generalizing lo with
  | zero =>
    intro d hd hd' hdn
    simp only [Nat.pow_zero] at hd'
    have e : d = lo := by omega
    subst d
    exact (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hdn)
  | succ m ih =>
    rw [trial, Bool.and_eq_true] at h
    intro d hd hd' hdn
    rw [Nat.pow_succ] at hd'
    by_cases hlt : d < lo+2^m
    · exact ih h.1 d hd hlt hdn
    · exact ih h.2 d (by omega) (by omega) hdn

theorem join {n a b c : Nat} (h : Avoid n a b) (h' : Avoid n b c) :
    Avoid n a c := by
  intro d hd hd' dvd
  by_cases hlt : d < b
  · exact h d hd hlt dvd
  · exact h' d (by omega) hd' dvd

theorem atomic_of_avoid {n N hi : Nat} (hn : 1 < n) (hb : n < hi*hi)
    (hd : n ∣ N) (ht : Avoid N 2 hi) : Atomic n := by
  intro d he
  obtain ⟨e, h⟩ := he
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · exact Or.inr (by simpa only [he1, Nat.mul_one] using h.symm)
  have hd2 : 2 ≤ d := by
    by_cases hz : d = 0
    · simp [hz] at h; omega
    · omega
  have he2 : 2 ≤ e := by
    by_cases hz : e = 0
    · simp [hz] at h; omega
    · omega
  by_cases hlt : d < hi
  · exact False.elim (ht d hd2 hlt (Nat.dvd_trans ⟨e, h⟩ hd))
  have he' : e < hi := by
    apply Nat.lt_of_not_ge
    intro hge
    have hl := Nat.mul_le_mul (show hi ≤ d by omega) hge
    omega
  exact False.elim (ht e he2 he' (Nat.dvd_trans ⟨d, h.trans (Nat.mul_comm ..)⟩ hd))

/-- A finite over-approximation suffices: no claim about primality
    or completeness of a proposed list is taken on faith. -/
def Covers (m n : Nat) (rs : List Nat) : Prop :=
  ∀ d : Nat, d ∣ n → d % m ∈ rs

theorem coversOne {m : Nat} (hm : 1 < m) : Covers m 1 [1] := by
  intro d hd
  rw [Nat.eq_one_of_dvd_one hd, Nat.mod_eq_of_lt hm]
  simp

def transition (m p : Nat) (rs ss : List Nat) : Bool :=
  rs.all fun r => ss.contains r && ss.contains ((r*p) % m)

theorem step {m n p : Nat} {rs ss : List Nat} (hr : Covers m n rs)
    (hp : Atomic p) (h : transition m p rs ss = true) :
    Covers m (n*p) ss := by
  intro d hd
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
  have h' := List.all_eq_true.mp h _ (hr u hu)
  rw [Bool.and_eq_true] at h'
  rcases hp v hv with rfl | rfl
  · rw [← huv, Nat.mul_one]
    exact List.contains_iff_mem.mp h'.1
  · rw [← huv, ← Nat.mod_mul_mod]
    exact List.contains_iff_mem.mp h'.2

def misses (m b : Nat) (rs : List Nat) : Bool :=
  rs.all fun r => (r+b) % m != 0

theorem exclude {n x : Nat} {rs : List Nat}
    (hc : Covers (4*x-n) ((n*x)*(n*x)) rs)
    (hm : misses (4*x-n) (n*x) rs = true) :
    ∀ y z : Nat, ¬ Solution n x y z := by
  intro y z hs
  obtain ⟨u, hu, hu'⟩ := necessary hs
  have h := bne_iff_ne.mp (List.all_eq_true.mp hm _ (hc u hu))
  rw [Nat.mod_add_mod] at h
  exact h hu'
/-- Trial-division wheel. Of each 30 consecutive divisors starting at
    2 mod 30, eight are coprime to 30. Others can be discarded because
    the tested product is coprime to 30. -/
def wheel (n lo : Nat) : Nat → Bool
  | 0 => (n % (lo+5) != 0) &&
         (n % (lo+9) != 0) &&
         (n % (lo+11) != 0) &&
         (n % (lo+15) != 0) &&
         (n % (lo+17) != 0) &&
         (n % (lo+21) != 0) &&
         (n % (lo+27) != 0) &&
         (n % (lo+29) != 0)
  | depth+1 => wheel n lo depth && wheel n (lo+30*2^depth) depth

theorem wheel_sound {n lo depth : Nat} (hl : lo%30 = 2) (hc : n.gcd 30 = 1)
    (h : wheel n lo depth = true) : Avoid n lo (lo+30*2^depth) := by
  induction depth generalizing lo with
  | zero =>
    intro d hd hd' hdn
    have cg : d.gcd 30 = 1 :=
      Nat.gcd_eq_one_iff.mp hc _ (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdn)
        (Nat.gcd_dvd_right _ _)
    have hr : (d%30).gcd 30 = 1 := by
      rw [← Nat.gcd_rec 30 d, Nat.gcd_comm]; exact cg
    have enum : ∀ r : Fin 30, r.val.gcd 30 = 1 →
        r.val = 1 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨
        r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 := by decide +kernel
    have hr' := enum ⟨d%30, Nat.mod_lt _ (by decide)⟩ hr
    simp only at hr'
    have hop : d = lo+5 ∨ d = lo+9 ∨ d = lo+11 ∨ d = lo+15 ∨ d = lo+17 ∨ d = lo+21 ∨ d = lo+27 ∨ d = lo+29 := by
      simp only [Nat.pow_zero, Nat.mul_one] at hd'
      omega
    simp only [wheel, Bool.and_eq_true, bne_iff_ne] at h
    have he := Nat.mod_eq_zero_of_dvd hdn
    rcases hop with h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 <;> subst d <;> simp_all
  | succ m ih =>
    rw [wheel, Bool.and_eq_true] at h
    intro d hd hd' hdn
    rw [Nat.pow_succ] at hd'
    by_cases hlt : d < lo+30*2^m
    · exact ih hl h.1 d hd hlt hdn
    · exact ih (by omega) h.2 d (by omega) (by omega) hdn

-- One shared trial for all proposed prime factors greater than 368642.
private def largeProduct : Nat := 1883501817370381342994019690273917088520942563407990789517063148359450266470263076189375439578925958235511271666656355322618140520329170354072760032537092634205971261
set_option maxHeartbeats 0
set_option maxRecDepth 4096
private theorem bigGcd : largeProduct.gcd 30 = 1 := by decide +kernel
private theorem block0 : Avoid largeProduct 2 30722 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block1 : Avoid largeProduct 30722 61442 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block2 : Avoid largeProduct 61442 92162 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block3 : Avoid largeProduct 92162 122882 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block4 : Avoid largeProduct 122882 153602 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block5 : Avoid largeProduct 153602 184322 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block6 : Avoid largeProduct 184322 215042 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block7 : Avoid largeProduct 215042 245762 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block8 : Avoid largeProduct 245762 276482 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block9 : Avoid largeProduct 276482 307202 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block10 : Avoid largeProduct 307202 337922 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem block11 : Avoid largeProduct 337922 368642 :=
  wheel_sound (depth := 10) (by decide) bigGcd (by decide +kernel)
private theorem largeTrial : Avoid largeProduct 2 368642 :=
  join block0 (join block1 (join block2 (join block3 (join block4 (join block5 (join block6 (join block7 (join block8 (join block9 (join block10 (block11)))))))))))

private theorem atom1200943 : Atomic 1200943 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom1999223 : Atomic 1999223 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom2899753 : Atomic 2899753 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom2996537 : Atomic 2996537 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom3230243 : Atomic 3230243 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom7177201 : Atomic 7177201 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom12727651 : Atomic 12727651 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom34114159 : Atomic 34114159 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom48997297 : Atomic 48997297 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom70390483 : Atomic 70390483 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom325938541 : Atomic 325938541 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom329520283 : Atomic 329520283 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom666363239 : Atomic 666363239 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom999544859 : Atomic 999544859 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom3748293221 : Atomic 3748293221 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom5997269153 : Atomic 5997269153 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom14993172881 : Atomic 14993172881 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom29986345757 : Atomic 29986345757 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom29986345771 : Atomic 29986345771 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom119945383009 : Atomic 119945383009 :=
  atomic_of_avoid (N := largeProduct) (hi := 368642) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) largeTrial
private theorem atom2 : Atomic 2 := by
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hne : d ≠ 0 := by intro he; rw [he] at hd; simp at hd
  omega
private theorem atom3 : Atomic 3 :=
  atomic_of_avoid (N := 3) (hi := 3) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 0) (by decide +kernel))
private theorem atom5 : Atomic 5 :=
  atomic_of_avoid (N := 5) (hi := 3) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 0) (by decide +kernel))
private theorem atom7 : Atomic 7 :=
  atomic_of_avoid (N := 7) (hi := 3) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 0) (by decide +kernel))
private theorem atom11 : Atomic 11 :=
  atomic_of_avoid (N := 11) (hi := 4) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 1) (by decide +kernel))
private theorem atom13 : Atomic 13 :=
  atomic_of_avoid (N := 13) (hi := 4) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 1) (by decide +kernel))
private theorem atom17 : Atomic 17 :=
  atomic_of_avoid (N := 17) (hi := 6) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 2) (by decide +kernel))
private theorem atom19 : Atomic 19 :=
  atomic_of_avoid (N := 19) (hi := 6) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 2) (by decide +kernel))
private theorem atom23 : Atomic 23 :=
  atomic_of_avoid (N := 23) (hi := 6) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 2) (by decide +kernel))
private theorem atom29 : Atomic 29 :=
  atomic_of_avoid (N := 29) (hi := 6) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 2) (by decide +kernel))
private theorem atom31 : Atomic 31 :=
  atomic_of_avoid (N := 31) (hi := 6) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 2) (by decide +kernel))
private theorem atom41 : Atomic 41 :=
  atomic_of_avoid (N := 41) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom43 : Atomic 43 :=
  atomic_of_avoid (N := 43) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom47 : Atomic 47 :=
  atomic_of_avoid (N := 47) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom53 : Atomic 53 :=
  atomic_of_avoid (N := 53) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom61 : Atomic 61 :=
  atomic_of_avoid (N := 61) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom71 : Atomic 71 :=
  atomic_of_avoid (N := 71) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom79 : Atomic 79 :=
  atomic_of_avoid (N := 79) (hi := 10) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom107 : Atomic 107 :=
  atomic_of_avoid (N := 107) (hi := 18) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 4) (by decide +kernel))
private theorem atom233 : Atomic 233 :=
  atomic_of_avoid (N := 233) (hi := 18) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 4) (by decide +kernel))
private theorem atom251 : Atomic 251 :=
  atomic_of_avoid (N := 251) (hi := 18) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 4) (by decide +kernel))
private theorem atom283 : Atomic 283 :=
  atomic_of_avoid (N := 283) (hi := 18) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 4) (by decide +kernel))
private theorem atom293 : Atomic 293 :=
  atomic_of_avoid (N := 293) (hi := 18) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 4) (by decide +kernel))
private theorem atom347 : Atomic 347 :=
  atomic_of_avoid (N := 347) (hi := 34) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 5) (by decide +kernel))
private theorem atom383 : Atomic 383 :=
  atomic_of_avoid (N := 383) (hi := 34) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 5) (by decide +kernel))
private theorem atom1151 : Atomic 1151 :=
  atomic_of_avoid (N := 1151) (hi := 34) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 5) (by decide +kernel))
private theorem atom1601 : Atomic 1601 :=
  atomic_of_avoid (N := 1601) (hi := 66) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 6) (by decide +kernel))
private theorem atom2089 : Atomic 2089 :=
  atomic_of_avoid (N := 2089) (hi := 66) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 6) (by decide +kernel))
private theorem atom2267 : Atomic 2267 :=
  atomic_of_avoid (N := 2267) (hi := 66) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 6) (by decide +kernel))
private theorem atom2389 : Atomic 2389 :=
  atomic_of_avoid (N := 2389) (hi := 66) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 6) (by decide +kernel))
private theorem atom4019 : Atomic 4019 :=
  atomic_of_avoid (N := 4019) (hi := 66) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 6) (by decide +kernel))
private theorem atom9283 : Atomic 9283 :=
  atomic_of_avoid (N := 9283) (hi := 130) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 7) (by decide +kernel))
private theorem atom9391 : Atomic 9391 :=
  atomic_of_avoid (N := 9391) (hi := 130) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 7) (by decide +kernel))
private theorem atom9623 : Atomic 9623 :=
  atomic_of_avoid (N := 9623) (hi := 130) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 7) (by decide +kernel))
private theorem atom10007 : Atomic 10007 :=
  atomic_of_avoid (N := 10007) (hi := 130) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 7) (by decide +kernel))
private theorem atom12281 : Atomic 12281 :=
  atomic_of_avoid (N := 12281) (hi := 130) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 7) (by decide +kernel))
private theorem atom27847 : Atomic 27847 :=
  atomic_of_avoid (N := 27847) (hi := 258) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 8) (by decide +kernel))
private theorem atom48449 : Atomic 48449 :=
  atomic_of_avoid (N := 48449) (hi := 258) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 8) (by decide +kernel))
private theorem atom64919 : Atomic 64919 :=
  atomic_of_avoid (N := 64919) (hi := 258) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 8) (by decide +kernel))
private theorem atom93911 : Atomic 93911 :=
  atomic_of_avoid (N := 93911) (hi := 514) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 9) (by decide +kernel))
private theorem atom137477 : Atomic 137477 :=
  atomic_of_avoid (N := 137477) (hi := 514) (by decide +kernel)
    (by decide +kernel) (Nat.dvd_refl _) (trial_sound (depth := 9) (by decide +kernel))

-- Shift 0: 4x - n = 3.
private theorem fail0 : ∀ y z, ¬ Solution target 29986345753 y z := by
  have r0 : Covers 3 1 [1] := coversOne (by decide)
  have r1 : Covers 3 119945383009 [1] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 3 839617681063 [1] :=
    step r1 atom7 (by decide +kernel)
  have r3 : Covers 3 10915029853819 [1] :=
    step r2 atom13 (by decide +kernel)
  have r4 : Covers 3 3596723726383885510777 [1] :=
    step r3 atom329520283 (by decide +kernel)
  have r5 : Covers 3 431410404938672866155752862187993 [1] :=
    step r4 atom119945383009 (by decide +kernel)
  have r6 : Covers 3 3019872834570710063090270035315951 [1] :=
    step r5 atom7 (by decide +kernel)
  have r7 : Covers 3 39258346849419230820173510459107363 [1] :=
    step r6 atom13 (by decide +kernel)
  have r8 : Covers 3 12936421563932783325505897275588518183143729 [1] :=
    step r7 atom329520283 (by decide +kernel)
  exact exclude r8 (by decide +kernel)

-- Shift 1: 4x - n = 7.
private theorem fail1 : ∀ y z, ¬ Solution target 29986345754 y z := by
  have r0 : Covers 7 1 [1] := coversOne (by decide)
  have r1 : Covers 7 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 7 239890766018 [1, 2, 4] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 7 10315302938774 [1, 2, 4] :=
    step r2 atom43 (by decide +kernel)
  have r4 : Covers 7 1103737414448818 [1, 2, 4] :=
    step r3 atom107 (by decide +kernel)
  have r5 : Covers 7 382996882813739846 [1, 2, 4] :=
    step r4 atom347 (by decide +kernel)
  have r6 : Covers 7 3596723726503830893786 [1, 2, 4] :=
    step r5 atom9391 (by decide +kernel)
  have r7 : Covers 7 431410404953059761060928568082074 [1, 2, 4] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 7 862820809906119522121857136164148 [1, 2, 4] :=
    step r7 atom2 (by decide +kernel)
  have r9 : Covers 7 37101294825963139451239856855058364 [1, 2, 4] :=
    step r8 atom43 (by decide +kernel)
  have r10 : Covers 7 3969838546378055921282664683491244948 [1, 2, 4] :=
    step r9 atom107 (by decide +kernel)
  have r11 : Covers 7 1377533975593185404685084645171461996956 [1, 2, 4] :=
    step r10 atom347 (by decide +kernel)
  have r12 : Covers 7 12936421564795604135397629902805199613413796 [1, 2, 4] :=
    step r11 atom9391 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 2: 4x - n = 11.
private theorem fail2 : ∀ y z, ¬ Solution target 29986345755 y z := by
  have r0 : Covers 11 1 [1] := coversOne (by decide)
  have r1 : Covers 11 119945383009 [1] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 11 359836149027 [1, 3] :=
    step r1 atom3 (by decide +kernel)
  have r3 : Covers 11 1079508447081 [1, 3, 9] :=
    step r2 atom3 (by decide +kernel)
  have r4 : Covers 11 5397542235405 [1, 3, 4, 5, 9] :=
    step r3 atom5 (by decide +kernel)
  have r5 : Covers 11 3596723726623776276795 [1, 3, 4, 5, 9] :=
    step r4 atom666363239 (by decide +kernel)
  have r6 : Covers 11 431410404967446655966104273976155 [1, 3, 4, 5, 9] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 11 1294231214902339967898312821928465 [1, 3, 4, 5, 9] :=
    step r6 atom3 (by decide +kernel)
  have r8 : Covers 11 3882693644707019903694938465785395 [1, 3, 4, 5, 9] :=
    step r7 atom3 (by decide +kernel)
  have r9 : Covers 11 19413468223535099518474692328926975 [1, 3, 4, 5, 9] :=
    step r8 atom5 (by decide +kernel)
  have r10 : Covers 11 12936421565658424945318136319832232455472025 [1, 3, 4, 5, 9] :=
    step r9 atom666363239 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 3: 4x - n = 15.
private theorem fail3 : ∀ y z, ¬ Solution target 29986345756 y z := by
  have r0 : Covers 15 1 [1] := coversOne (by decide)
  have r1 : Covers 15 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 15 239890766018 [1, 2, 4, 8] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 15 479781532036 [1, 2, 4, 8] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 15 9115849108684 [1, 2, 4, 8] :=
    step r3 atom19 (by decide +kernel)
  have r5 : Covers 15 282591322369204 [1, 2, 4, 8] :=
    step r4 atom31 (by decide +kernel)
  have r6 : Covers 15 3596723726743721659804 [1, 2, 4, 8] :=
    step r5 atom12727651 (by decide +kernel)
  have r7 : Covers 15 431410404981833550871279979870236 [1, 2, 4, 8] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 15 862820809963667101742559959740472 [1, 2, 4, 8] :=
    step r7 atom2 (by decide +kernel)
  have r9 : Covers 15 1725641619927334203485119919480944 [1, 2, 4, 8] :=
    step r8 atom2 (by decide +kernel)
  have r10 : Covers 15 32787190778619349866217278470137936 [1, 2, 4, 8] :=
    step r9 atom19 (by decide +kernel)
  have r11 : Covers 15 1016402914137199845852735632574276016 [1, 2, 4, 8] :=
    step r10 atom31 (by decide +kernel)
  have r12 : Covers 15 12936421566521245755267416526669616709318416 [1, 2, 4, 8] :=
    step r11 atom12727651 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 4: 4x - n = 19.
private theorem fail4 : ∀ y z, ¬ Solution target 29986345757 y z := by
  have r0 : Covers 19 1 [1] := coversOne (by decide)
  have r1 : Covers 19 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 19 3596723726863667042813 [1, 4] :=
    step r1 atom29986345757 (by decide +kernel)
  have r3 : Covers 19 431410404996220445776455685764317 [1, 4, 16] :=
    step r2 atom119945383009 (by decide +kernel)
  have r4 : Covers 19 12936421567384066565245470523317352374952969 [1, 4, 16] :=
    step r3 atom29986345757 (by decide +kernel)
  exact exclude r4 (by decide +kernel)

-- Shift 5: 4x - n = 23.
private theorem fail5 : ∀ y z, ¬ Solution target 29986345758 y z := by
  have r0 : Covers 23 1 [1] := coversOne (by decide)
  have r1 : Covers 23 119945383009 [1, 13] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 23 239890766018 [1, 2, 3, 13] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 23 719672298054 [1, 2, 3, 6, 9, 13, 16] :=
    step r2 atom3 (by decide +kernel)
  have r4 : Covers 23 51096733161834 [1, 2, 3, 4, 6, 9, 12, 13, 16, 18] :=
    step r3 atom71 (by decide +kernel)
  have r5 : Covers 23 3596723726983612425822 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r4 atom70390483 (by decide +kernel)
  have r6 : Covers 23 431410405010607340681631391658398 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 23 862820810021214681363262783316796 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r6 atom2 (by decide +kernel)
  have r8 : Covers 23 2588462430063644044089788349950388 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r7 atom3 (by decide +kernel)
  have r9 : Covers 23 183780832534518727130374972846477548 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r8 atom71 (by decide +kernel)
  have r10 : Covers 23 12936421568246887375252298309775439452375684 [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] :=
    step r9 atom70390483 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 6: 4x - n = 27.
private theorem fail6 : ∀ y z, ¬ Solution target 29986345759 y z := by
  have r0 : Covers 27 1 [1] := coversOne (by decide)
  have r1 : Covers 27 119945383009 [1, 25] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 27 1200293447771063 [1, 17, 20, 25] :=
    step r1 atom10007 (by decide +kernel)
  have r3 : Covers 27 3596723727103557808831 [1, 8, 13, 17, 20, 23, 25] :=
    step r2 atom2996537 (by decide +kernel)
  have r4 : Covers 27 431410405024994235586807097552479 [1, 4, 8, 11, 13, 14, 17, 20, 23, 25] :=
    step r3 atom119945383009 (by decide +kernel)
  have r5 : Covers 27 4317123923085117315517178625207657353 [1, 4, 5, 8, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25] :=
    step r4 atom10007 (by decide +kernel)
  have r6 : Covers 27 12936421569109708185287899886043877941586561 [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25] :=
    step r5 atom2996537 (by decide +kernel)
  exact exclude r6 (by decide +kernel)

-- Shift 7: 4x - n = 31.
private theorem fail7 : ∀ y z, ¬ Solution target 29986345760 y z := by
  have r0 : Covers 31 1 [1] := coversOne (by decide)
  have r1 : Covers 31 119945383009 [1, 16] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 31 239890766018 [1, 2, 16] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 31 479781532036 [1, 2, 4, 16] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 31 959563064072 [1, 2, 4, 8, 16] :=
    step r3 atom2 (by decide +kernel)
  have r5 : Covers 31 1919126128144 [1, 2, 4, 8, 16] :=
    step r4 atom2 (by decide +kernel)
  have r6 : Covers 31 3838252256288 [1, 2, 4, 8, 16] :=
    step r5 atom2 (by decide +kernel)
  have r7 : Covers 31 19191261281440 [1, 2, 4, 5, 8, 9, 10, 16, 18, 20] :=
    step r6 atom5 (by decide +kernel)
  have r8 : Covers 31 134338828970080 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r7 atom7 (by decide +kernel)
  have r9 : Covers 31 940371802790560 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r8 atom7 (by decide +kernel)
  have r10 : Covers 31 1505535256267686560 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r9 atom1601 (by decide +kernel)
  have r11 : Covers 31 3596723727223503191840 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r10 atom2389 (by decide +kernel)
  have r12 : Covers 31 431410405039381130491982803446560 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r11 atom119945383009 (by decide +kernel)
  have r13 : Covers 31 862820810078762260983965606893120 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r12 atom2 (by decide +kernel)
  have r14 : Covers 31 1725641620157524521967931213786240 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r13 atom2 (by decide +kernel)
  have r15 : Covers 31 3451283240315049043935862427572480 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r14 atom2 (by decide +kernel)
  have r16 : Covers 31 6902566480630098087871724855144960 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r15 atom2 (by decide +kernel)
  have r17 : Covers 31 13805132961260196175743449710289920 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r16 atom2 (by decide +kernel)
  have r18 : Covers 31 69025664806300980878717248551449600 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r17 atom5 (by decide +kernel)
  have r19 : Covers 31 483179653644106866151020739860147200 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r18 atom7 (by decide +kernel)
  have r20 : Covers 31 3382257575508748063057145179021030400 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r19 atom7 (by decide +kernel)
  have r21 : Covers 31 5414994378389505648954489431612669670400 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r20 atom1601 (by decide +kernel)
  have r22 : Covers 31 12936421569972528995352275252122667842585600 [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28] :=
    step r21 atom2389 (by decide +kernel)
  exact exclude r22 (by decide +kernel)

-- Shift 8: 4x - n = 35.
private theorem fail8 : ∀ y z, ¬ Solution target 29986345761 y z := by
  have r0 : Covers 35 1 [1] := coversOne (by decide)
  have r1 : Covers 35 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 35 359836149027 [1, 3, 4, 12] :=
    step r1 atom3 (by decide +kernel)
  have r3 : Covers 35 105431991664911 [1, 3, 4, 12, 13, 16, 17] :=
    step r2 atom293 (by decide +kernel)
  have r4 : Covers 35 3596723727343448574849 [1, 3, 4, 9, 12, 13, 16, 17, 27] :=
    step r3 atom34114159 (by decide +kernel)
  have r5 : Covers 35 431410405053768025397158509340641 [1, 3, 4, 9, 12, 13, 16, 17, 27, 29, 33] :=
    step r4 atom119945383009 (by decide +kernel)
  have r6 : Covers 35 1294231215161304076191475528021923 [1, 3, 4, 9, 11, 12, 13, 16, 17, 27, 29, 33] :=
    step r5 atom3 (by decide +kernel)
  have r7 : Covers 35 379209746042262094324102329710423439 [1, 3, 4, 9, 11, 12, 13, 16, 17, 27, 29, 33] :=
    step r6 atom293 (by decide +kernel)
  have r8 : Covers 35 12936421570835349805445424408011809155372801 [1, 3, 4, 9, 11, 12, 13, 16, 17, 27, 29, 33] :=
    step r7 atom34114159 (by decide +kernel)
  exact exclude r8 (by decide +kernel)

-- Shift 9: 4x - n = 39.
private theorem fail9 : ∀ y z, ¬ Solution target 29986345762 y z := by
  have r0 : Covers 39 1 [1] := coversOne (by decide)
  have r1 : Covers 39 119945383009 [1, 10] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 39 239890766018 [1, 2, 10, 20] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 39 3596723727463393957858 [1, 2, 10, 11, 20, 22, 25, 32] :=
    step r2 atom14993172881 (by decide +kernel)
  have r4 : Covers 39 431410405068154920302334215234722 [1, 2, 5, 8, 10, 11, 16, 20, 22, 25, 32] :=
    step r3 atom119945383009 (by decide +kernel)
  have r5 : Covers 39 862820810136309840604668430469444 [1, 2, 4, 5, 8, 10, 11, 16, 20, 22, 25, 32] :=
    step r4 atom2 (by decide +kernel)
  have r6 : Covers 39 12936421571698170615567347353711301879948164 [1, 2, 4, 5, 8, 10, 11, 16, 20, 22, 25, 32] :=
    step r5 atom14993172881 (by decide +kernel)
  exact exclude r6 (by decide +kernel)

-- Shift 10: 4x - n = 43.
private theorem fail10 : ∀ y z, ¬ Solution target 29986345763 y z := by
  have r0 : Covers 43 1 [1] := coversOne (by decide)
  have r1 : Covers 43 119945383009 [1, 36] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 43 1319399213099 [1, 9, 11, 36] :=
    step r1 atom11 (by decide +kernel)
  have r3 : Covers 43 104232537834821 [1, 6, 9, 11, 23, 36] :=
    step r2 atom79 (by decide +kernel)
  have r4 : Covers 43 26162366996540071 [1, 6, 9, 11, 23, 36] :=
    step r3 atom251 (by decide +kernel)
  have r5 : Covers 43 3596723727583339340867 [1, 6, 9, 11, 23, 36] :=
    step r4 atom137477 (by decide +kernel)
  have r6 : Covers 43 431410405082541815207509921128803 [1, 6, 9, 11, 23, 36] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 43 4745514455907959967282609132416833 [1, 6, 9, 11, 13, 23, 35, 36, 38] :=
    step r6 atom11 (by decide +kernel)
  have r8 : Covers 43 374895642016728837415326121460929807 [1, 6, 9, 11, 13, 23, 35, 36, 38] :=
    step r7 atom79 (by decide +kernel)
  have r9 : Covers 43 94098806146198938191246856486693381557 [1, 6, 9, 11, 13, 23, 35, 36, 38] :=
    step r8 atom251 (by decide +kernel)
  have r10 : Covers 43 12936421572560991425718044089221146016311689 [1, 6, 9, 11, 13, 23, 35, 36, 38] :=
    step r9 atom137477 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 11: 4x - n = 47.
private theorem fail11 : ∀ y z, ¬ Solution target 29986345764 y z := by
  have r0 : Covers 47 1 [1] := coversOne (by decide)
  have r1 : Covers 47 119945383009 [1, 34] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 47 239890766018 [1, 2, 21, 34] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 47 479781532036 [1, 2, 4, 21, 34, 42] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 47 1439344596108 [1, 2, 3, 4, 6, 8, 12, 16, 21, 32, 34, 42] :=
    step r3 atom3 (by decide +kernel)
  have r5 : Covers 47 4318033788324 [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 21, 24, 32, 34, 36, 42] :=
    step r4 atom3 (by decide +kernel)
  have r6 : Covers 47 73406574401508 [1, 2, 3, 4, 6, 8, 9, 12, 14, 16, 17, 18, 21, 24, 27, 28, 32, 34, 36, 37, 42] :=
    step r5 atom17 (by decide +kernel)
  have r7 : Covers 47 3596723727703284723876 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r6 atom48997297 (by decide +kernel)
  have r8 : Covers 47 431410405096928710112685627022884 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r7 atom119945383009 (by decide +kernel)
  have r9 : Covers 47 862820810193857420225371254045768 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r8 atom2 (by decide +kernel)
  have r10 : Covers 47 1725641620387714840450742508091536 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r9 atom2 (by decide +kernel)
  have r11 : Covers 47 5176924861163144521352227524274608 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r10 atom3 (by decide +kernel)
  have r12 : Covers 47 15530774583489433564056682572823824 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r11 atom3 (by decide +kernel)
  have r13 : Covers 47 264023167919320370588963603738005008 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r12 atom17 (by decide +kernel)
  have r14 : Covers 47 12936421573423812235897514614541341564463376 [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 32, 34, 36, 37, 42] :=
    step r13 atom48997297 (by decide +kernel)
  exact exclude r14 (by decide +kernel)

-- Shift 12: 4x - n = 51.
private theorem fail12 : ∀ y z, ¬ Solution target 29986345765 y z := by
  have r0 : Covers 51 1 [1] := coversOne (by decide)
  have r1 : Covers 51 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 51 599726915045 [1, 4, 5, 20] :=
    step r1 atom5 (by decide +kernel)
  have r3 : Covers 51 3596723727823230106885 [1, 4, 5, 11, 20, 41] :=
    step r2 atom5997269153 (by decide +kernel)
  have r4 : Covers 51 431410405111315605017861332916965 [1, 4, 5, 11, 16, 20, 29, 41, 44] :=
    step r3 atom119945383009 (by decide +kernel)
  have r5 : Covers 51 2157052025556578025089306664584825 [1, 4, 5, 11, 16, 20, 25, 29, 41, 43, 44, 49] :=
    step r4 atom5 (by decide +kernel)
  have r6 : Covers 51 12936421574286633046105758929671888524403225 [1, 4, 5, 11, 16, 19, 20, 25, 29, 41, 43, 44, 49] :=
    step r5 atom5997269153 (by decide +kernel)
  exact exclude r6 (by decide +kernel)

-- Shift 13: 4x - n = 55.
private theorem fail13 : ∀ y z, ¬ Solution target 29986345766 y z := by
  have r0 : Covers 55 1 [1] := coversOne (by decide)
  have r1 : Covers 55 119945383009 [1, 34] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 55 239890766018 [1, 2, 13, 34] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 55 3118579958234 [1, 2, 4, 13, 26, 34] :=
    step r2 atom13 (by decide +kernel)
  have r4 : Covers 55 38299280467071754 [1, 2, 4, 9, 13, 16, 26, 31, 32, 34, 43, 49] :=
    step r3 atom12281 (by decide +kernel)
  have r5 : Covers 55 3596723727943175489894 [1, 2, 4, 7, 8, 9, 13, 14, 16, 18, 26, 31, 32, 34, 36, 43, 49, 52] :=
    step r4 atom93911 (by decide +kernel)
  have r6 : Covers 55 431410405125702499923037038811046 [1, 2, 4, 7, 8, 9, 13, 14, 16, 18, 26, 31, 32, 34, 36, 43, 49, 52] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 55 862820810251404999846074077622092 [1, 2, 4, 7, 8, 9, 13, 14, 16, 17, 18, 26, 28, 31, 32, 34, 36, 43, 49, 52] :=
    step r6 atom2 (by decide +kernel)
  have r8 : Covers 55 11216670533268264997998963009087196 [1, 2, 4, 7, 8, 9, 13, 14, 16, 17, 18, 26, 28, 31, 32, 34, 36, 43, 49, 52] :=
    step r7 atom13 (by decide +kernel)
  have r9 : Covers 55 137751930819067562440425264714599854076 [1, 2, 4, 7, 8, 9, 13, 14, 16, 17, 18, 26, 28, 31, 32, 34, 36, 43, 49, 52] :=
    step r8 atom12281 (by decide +kernel)
  have r10 : Covers 55 12936421575149453856342777034612786896131236 [1, 2, 4, 7, 8, 9, 13, 14, 16, 17, 18, 26, 28, 31, 32, 34, 36, 43, 49, 52] :=
    step r9 atom93911 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 14: 4x - n = 59.
private theorem fail14 : ∀ y z, ¬ Solution target 29986345767 y z := by
  have r0 : Covers 59 1 [1] := coversOne (by decide)
  have r1 : Covers 59 119945383009 [1, 22] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 59 359836149027 [1, 3, 7, 22] :=
    step r1 atom3 (by decide +kernel)
  have r3 : Covers 59 2518853043189 [1, 3, 7, 21, 22, 36, 49] :=
    step r2 atom7 (by decide +kernel)
  have r4 : Covers 59 73046738252481 [1, 3, 5, 7, 19, 21, 22, 26, 28, 29, 36, 41, 48, 49] :=
    step r3 atom29 (by decide +kernel)
  have r5 : Covers 59 2994916268351721 [1, 3, 4, 5, 7, 9, 12, 17, 19, 21, 22, 26, 27, 28, 29, 35, 36, 41, 48, 49, 51] :=
    step r4 atom41 (by decide +kernel)
  have r6 : Covers 59 3596723728063120872903 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r5 atom1200943 (by decide +kernel)
  have r7 : Covers 59 431410405140089394828212744705127 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 59 1294231215420268184484638234115381 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r7 atom3 (by decide +kernel)
  have r9 : Covers 59 9059618507941877291392467638807667 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r8 atom7 (by decide +kernel)
  have r10 : Covers 59 262728936730314441450381561525422343 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r9 atom29 (by decide +kernel)
  have r11 : Covers 59 10771886405942892099465644022542316063 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r10 atom41 (by decide +kernel)
  have r12 : Covers 59 12936421576012274666608568929364036679647409 [1, 3, 4, 5, 7, 9, 12, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 35, 36, 41, 45, 46, 48, 49, 51, 53, 57] :=
    step r11 atom1200943 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 15: 4x - n = 63.
private theorem fail15 : ∀ y z, ¬ Solution target 29986345768 y z := by
  have r0 : Covers 63 1 [1] := coversOne (by decide)
  have r1 : Covers 63 119945383009 [1, 25] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 63 239890766018 [1, 2, 25, 50] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 63 479781532036 [1, 2, 4, 25, 37, 50] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 63 959563064072 [1, 2, 4, 8, 11, 25, 37, 50] :=
    step r3 atom2 (by decide +kernel)
  have r5 : Covers 63 3596723728183066255912 [1, 2, 4, 8, 11, 22, 23, 25, 37, 43, 46, 50, 53] :=
    step r4 atom3748293221 (by decide +kernel)
  have r6 : Covers 63 431410405154476289733388450599208 [1, 2, 4, 8, 11, 16, 22, 23, 25, 37, 43, 46, 50, 53, 58] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 63 862820810308952579466776901198416 [1, 2, 4, 8, 11, 16, 22, 23, 25, 29, 32, 37, 43, 44, 46, 50, 53, 58] :=
    step r6 atom2 (by decide +kernel)
  have r8 : Covers 63 1725641620617905158933553802396832 [1, 2, 4, 8, 11, 16, 22, 23, 25, 29, 32, 37, 43, 44, 46, 50, 53, 58] :=
    step r7 atom2 (by decide +kernel)
  have r9 : Covers 63 3451283241235810317867107604793664 [1, 2, 4, 8, 11, 16, 22, 23, 25, 29, 32, 37, 43, 44, 46, 50, 53, 58] :=
    step r8 atom2 (by decide +kernel)
  have r10 : Covers 63 12936421576875095476903134613925637874951744 [1, 2, 4, 8, 11, 16, 22, 23, 25, 29, 32, 37, 43, 44, 46, 50, 53, 58] :=
    step r9 atom3748293221 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 16: 4x - n = 67.
private theorem fail16 : ∀ y z, ¬ Solution target 29986345769 y z := by
  have r0 : Covers 67 1 [1] := coversOne (by decide)
  have r1 : Covers 67 119945383009 [1, 10] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 67 1113452990472547 [1, 10, 35, 37] :=
    step r1 atom9283 (by decide +kernel)
  have r3 : Covers 67 3596723728303011638921 [1, 10, 25, 35, 36, 37, 39, 55] :=
    step r2 atom3230243 (by decide +kernel)
  have r4 : Covers 67 431410405168863184638564156493289 [1, 10, 14, 15, 25, 33, 35, 36, 37, 39, 49, 55] :=
    step r3 atom119945383009 (by decide +kernel)
  have r5 : Covers 67 4004782791182556942999791064727201787 [1, 4, 10, 14, 15, 19, 22, 25, 29, 33, 35, 36, 37, 39, 49, 54, 55, 59] :=
    step r4 atom9283 (by decide +kernel)
  have r6 : Covers 67 12936421577737916287226474088297590482044241 [1, 4, 10, 14, 15, 19, 22, 23, 25, 29, 33, 35, 36, 37, 39, 47, 49, 54, 55, 59, 64] :=
    step r5 atom3230243 (by decide +kernel)
  exact exclude r6 (by decide +kernel)

-- Shift 17: 4x - n = 71.
private theorem fail17 : ∀ y z, ¬ Solution target 29986345770 y z := by
  have r0 : Covers 71 1 [1] := coversOne (by decide)
  have r1 : Covers 71 119945383009 [1, 48] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 71 239890766018 [1, 2, 25, 48] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 71 719672298054 [1, 2, 3, 4, 6, 25, 48] :=
    step r2 atom3 (by decide +kernel)
  have r4 : Covers 71 3598361490270 [1, 2, 3, 4, 5, 6, 10, 15, 20, 25, 27, 30, 48, 54] :=
    step r3 atom5 (by decide +kernel)
  have r5 : Covers 71 3596723728422957021930 [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 27, 30, 43, 45, 48, 50, 54, 58] :=
    step r4 atom999544859 (by decide +kernel)
  have r6 : Covers 71 431410405183250079543739862387370 [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 20, 25, 27, 29, 30, 32, 36, 37, 43, 45, 48, 50, 54, 57, 58, 64] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 71 862820810366500159087479724774740 [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 19, 20, 24, 25, 27, 29, 30, 32, 36, 37, 40, 43, 45, 48, 50, 54, 57, 58, 60, 64] :=
    step r6 atom2 (by decide +kernel)
  have r8 : Covers 71 2588462431099500477262439174324220 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 19, 20, 24, 25, 27, 29, 30, 32, 36, 37, 38, 40, 43, 45, 48, 49, 50, 54, 57, 58, 60, 64] :=
    step r7 atom3 (by decide +kernel)
  have r9 : Covers 71 12942312155497502386312195871621100 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 19, 20, 24, 25, 27, 29, 30, 32, 36, 37, 38, 40, 43, 45, 48, 49, 50, 54, 57, 58, 60, 64] :=
    step r8 atom5 (by decide +kernel)
  have r10 : Covers 71 12936421578600737097578587352479894500924900 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 19, 20, 24, 25, 27, 29, 30, 32, 36, 37, 38, 40, 43, 45, 48, 49, 50, 54, 57, 58, 60, 64] :=
    step r9 atom999544859 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 18: 4x - n = 75.
private theorem fail18 : ∀ y z, ¬ Solution target 29986345771 y z := by
  have r0 : Covers 75 1 [1] := coversOne (by decide)
  have r1 : Covers 75 119945383009 [1, 34] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 75 3596723728542902404939 [1, 34, 46, 64] :=
    step r1 atom29986345771 (by decide +kernel)
  have r3 : Covers 75 431410405197636974448915568281451 [1, 31, 34, 46, 64] :=
    step r2 atom119945383009 (by decide +kernel)
  have r4 : Covers 75 12936421579463557907959474406472549931593721 [1, 16, 19, 31, 34, 46, 64] :=
    step r3 atom29986345771 (by decide +kernel)
  exact exclude r4 (by decide +kernel)

-- Shift 19: 4x - n = 79.
private theorem fail19 : ∀ y z, ¬ Solution target 29986345772 y z := by
  have r0 : Covers 79 1 [1] := coversOne (by decide)
  have r1 : Covers 79 119945383009 [1, 36] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 79 239890766018 [1, 2, 36, 72] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 79 479781532036 [1, 2, 4, 36, 65, 72] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 79 11034975236828 [1, 2, 4, 13, 23, 36, 38, 46, 65, 72, 73, 76] :=
    step r3 atom23 (by decide +kernel)
  have r5 : Covers 79 3596723728662847787948 [1, 2, 4, 8, 9, 13, 21, 22, 23, 25, 31, 36, 38, 44, 45, 46, 50, 62, 65, 72, 73, 76] :=
    step r4 atom325938541 (by decide +kernel)
  have r6 : Covers 79 431410405212023869354091274175532 [1, 2, 4, 8, 9, 10, 13, 20, 21, 22, 23, 25, 31, 32, 36, 38, 40, 44, 45, 46, 49, 50, 51, 62, 64, 65, 72, 73, 76] :=
    step r5 atom119945383009 (by decide +kernel)
  have r7 : Covers 79 862820810424047738708182548351064 [1, 2, 4, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 31, 32, 36, 38, 40, 42, 44, 45, 46, 49, 50, 51, 62, 64, 65, 67, 72, 73, 76] :=
    step r6 atom2 (by decide +kernel)
  have r8 : Covers 79 1725641620848095477416365096702128 [1, 2, 4, 5, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 31, 32, 36, 38, 40, 42, 44, 45, 46, 49, 50, 51, 52, 55, 62, 64, 65, 67, 72, 73, 76] :=
    step r7 atom2 (by decide +kernel)
  have r9 : Covers 79 39689757279506195980576397224148944 [1, 2, 4, 5, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 31, 32, 36, 38, 40, 42, 44, 45, 46, 49, 50, 51, 52, 55, 62, 64, 65, 67, 72, 73, 76] :=
    step r8 atom23 (by decide +kernel)
  have r10 : Covers 79 12936421580326378718369135250275556774050704 [1, 2, 4, 5, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 31, 32, 36, 38, 40, 42, 44, 45, 46, 49, 50, 51, 52, 55, 62, 64, 65, 67, 72, 73, 76] :=
    step r9 atom325938541 (by decide +kernel)
  exact exclude r10 (by decide +kernel)

-- Shift 20: 4x - n = 83.
private theorem fail20 : ∀ y z, ¬ Solution target 29986345773 y z := by
  have r0 : Covers 83 1 [1] := coversOne (by decide)
  have r1 : Covers 83 119945383009 [1, 41] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 83 359836149027 [1, 3, 40, 41] :=
    step r1 atom3 (by decide +kernel)
  have r3 : Covers 83 1079508447081 [1, 3, 9, 37, 40, 41] :=
    step r2 atom3 (by decide +kernel)
  have r4 : Covers 83 3238525341243 [1, 3, 9, 27, 28, 37, 40, 41] :=
    step r3 atom3 (by decide +kernel)
  have r5 : Covers 83 1240355205696069 [1, 3, 9, 16, 17, 27, 28, 37, 40, 41, 44, 48, 49, 51, 61, 70] :=
    step r4 atom383 (by decide +kernel)
  have r6 : Covers 83 3596723728782793170957 [1, 3, 4, 9, 12, 16, 17, 26, 27, 28, 29, 31, 37, 38, 40, 41, 44, 48, 49, 51, 61, 64, 65, 68, 70, 77, 78, 81] :=
    step r5 atom2899753 (by decide +kernel)
  have r7 : Covers 83 431410405226410764259266980069613 [1, 3, 4, 9, 11, 12, 16, 17, 21, 23, 26, 27, 28, 29, 31, 33, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 83 1294231215679232292777800940208839 [1, 3, 4, 9, 10, 11, 12, 16, 17, 21, 23, 26, 27, 28, 29, 31, 33, 36, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r7 atom3 (by decide +kernel)
  have r9 : Covers 83 3882693647037696878333402820626517 [1, 3, 4, 9, 10, 11, 12, 16, 17, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r8 atom3 (by decide +kernel)
  have r10 : Covers 83 11648080941113090635000208461879551 [1, 3, 4, 7, 9, 10, 11, 12, 16, 17, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r9 atom3 (by decide +kernel)
  have r11 : Covers 83 4461215000446313713205079840899868033 [1, 3, 4, 7, 9, 10, 11, 12, 16, 17, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r10 atom383 (by decide +kernel)
  have r12 : Covers 83 12936421581189199528807569883888915028295849 [1, 3, 4, 7, 9, 10, 11, 12, 16, 17, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 40, 41, 44, 48, 49, 51, 59, 61, 63, 64, 65, 68, 69, 70, 75, 77, 78, 81] :=
    step r11 atom2899753 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 21: 4x - n = 87.
private theorem fail21 : ∀ y z, ¬ Solution target 29986345774 y z := by
  have r0 : Covers 87 1 [1] := coversOne (by decide)
  have r1 : Covers 87 119945383009 [1, 28] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 87 239890766018 [1, 2, 28, 56] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 87 1679235362126 [1, 2, 7, 14, 22, 28, 44, 56] :=
    step r2 atom7 (by decide +kernel)
  have r4 : Covers 87 18471588983386 [1, 2, 7, 11, 14, 22, 28, 44, 47, 49, 56, 67, 68, 77] :=
    step r3 atom11 (by decide +kernel)
  have r5 : Covers 87 74237316124228334 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r4 atom4019 (by decide +kernel)
  have r6 : Covers 87 3596723728902738553966 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r5 atom48449 (by decide +kernel)
  have r7 : Covers 87 431410405240797659164442685963694 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 87 862820810481595318328885371927388 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r7 atom2 (by decide +kernel)
  have r9 : Covers 87 6039745673371167228302197603491716 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r8 atom7 (by decide +kernel)
  have r10 : Covers 87 66437202407082839511324173638408876 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r9 atom11 (by decide +kernel)
  have r11 : Covers 87 267011116474065931996011853852765272644 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r10 atom4019 (by decide +kernel)
  have r12 : Covers 87 12936421582052020339274778307312624694329156 [1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 22, 25, 26, 28, 32, 34, 41, 44, 47, 49, 50, 52, 56, 64, 67, 68, 77, 82] :=
    step r11 atom48449 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 22: 4x - n = 91.
private theorem fail22 : ∀ y z, ¬ Solution target 29986345775 y z := by
  have r0 : Covers 91 1 [1] := coversOne (by decide)
  have r1 : Covers 91 119945383009 [1, 88] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 91 599726915045 [1, 5, 76, 88] :=
    step r1 atom5 (by decide +kernel)
  have r3 : Covers 91 2998634575225 [1, 5, 16, 25, 76, 88] :=
    step r2 atom5 (by decide +kernel)
  have r4 : Covers 91 56974056929275 [1, 4, 5, 16, 19, 20, 25, 31, 34, 76, 79, 88] :=
    step r3 atom19 (by decide +kernel)
  have r5 : Covers 91 129160187058666425 [1, 4, 5, 16, 19, 20, 22, 24, 25, 29, 30, 31, 34, 51, 54, 59, 73, 76, 79, 83, 88] :=
    step r4 atom2267 (by decide +kernel)
  have r6 : Covers 91 3596723729022683936975 [1, 4, 5, 16, 19, 20, 22, 24, 25, 29, 30, 31, 34, 51, 54, 59, 73, 76, 79, 83, 88] :=
    step r5 atom27847 (by decide +kernel)
  have r7 : Covers 91 431410405255184554069618391857775 [1, 4, 5, 9, 16, 19, 20, 22, 24, 25, 29, 30, 31, 34, 36, 43, 45, 51, 54, 59, 73, 76, 79, 80, 83, 88, 89] :=
    step r6 atom119945383009 (by decide +kernel)
  have r8 : Covers 91 2157052026275922770348091959288875 [1, 4, 5, 9, 16, 19, 20, 22, 24, 25, 29, 30, 31, 33, 34, 36, 43, 45, 51, 54, 59, 64, 73, 76, 79, 80, 81, 83, 88, 89] :=
    step r7 atom5 (by decide +kernel)
  have r9 : Covers 91 10785260131379613851740459796444375 [1, 4, 5, 9, 16, 19, 20, 22, 24, 25, 29, 30, 31, 33, 34, 36, 41, 43, 45, 47, 51, 54, 59, 64, 73, 74, 76, 79, 80, 81, 83, 88, 89] :=
    step r8 atom5 (by decide +kernel)
  have r10 : Covers 91 204919942496212663183068736132443125 [1, 4, 5, 9, 16, 19, 20, 22, 24, 25, 29, 30, 31, 33, 34, 36, 41, 43, 45, 47, 51, 53, 54, 59, 64, 73, 74, 76, 79, 80, 81, 83, 88, 89] :=
    step r9 atom19 (by decide +kernel)
  have r11 : Covers 91 464553509638914107436016824812248564375 [1, 4, 5, 6, 9, 16, 19, 20, 22, 23, 24, 25, 29, 30, 31, 33, 34, 36, 41, 43, 45, 47, 51, 53, 54, 59, 64, 73, 74, 76, 79, 80, 81, 83, 88, 89] :=
    step r10 atom2267 (by decide +kernel)
  have r12 : Covers 91 12936421582914841149770760520546685772150625 [1, 4, 5, 6, 9, 16, 19, 20, 22, 23, 24, 25, 29, 30, 31, 33, 34, 36, 41, 43, 45, 47, 51, 53, 54, 59, 64, 73, 74, 76, 79, 80, 81, 83, 88, 89] :=
    step r11 atom27847 (by decide +kernel)
  exact exclude r12 (by decide +kernel)

-- Shift 23: 4x - n = 95.
private theorem fail23 : ∀ y z, ¬ Solution target 29986345776 y z := by
  have r0 : Covers 95 1 [1] := coversOne (by decide)
  have r1 : Covers 95 119945383009 [1, 4] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 95 239890766018 [1, 2, 4, 8] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 95 479781532036 [1, 2, 4, 8, 16] :=
    step r2 atom2 (by decide +kernel)
  have r4 : Covers 95 959563064072 [1, 2, 4, 8, 16, 32] :=
    step r3 atom2 (by decide +kernel)
  have r5 : Covers 95 1919126128144 [1, 2, 4, 8, 16, 32, 64] :=
    step r4 atom2 (by decide +kernel)
  have r6 : Covers 95 5757378384432 [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64] :=
    step r5 atom3 (by decide +kernel)
  have r7 : Covers 95 55403252193389136 [1, 2, 3, 4, 6, 7, 8, 12, 14, 16, 17, 24, 28, 32, 34, 41, 48, 51, 56, 64, 68, 73, 82, 84] :=
    step r6 atom9623 (by decide +kernel)
  have r8 : Covers 95 3596723729142629319984 [1, 2, 3, 4, 6, 7, 8, 12, 14, 16, 17, 24, 28, 32, 33, 34, 41, 43, 48, 51, 56, 64, 68, 69, 73, 82, 84, 86] :=
    step r7 atom64919 (by decide +kernel)
  have r9 : Covers 95 431410405269571448974794097751856 [1, 2, 3, 4, 6, 7, 8, 12, 14, 16, 17, 24, 28, 32, 33, 34, 37, 41, 43, 48, 51, 56, 59, 64, 66, 68, 69, 73, 77, 82, 84, 86] :=
    step r8 atom119945383009 (by decide +kernel)
  have r10 : Covers 95 862820810539142897949588195503712 [1, 2, 3, 4, 6, 7, 8, 12, 14, 16, 17, 23, 24, 28, 32, 33, 34, 37, 41, 43, 48, 51, 56, 59, 64, 66, 68, 69, 73, 74, 77, 82, 84, 86] :=
    step r9 atom2 (by decide +kernel)
  have r11 : Covers 95 1725641621078285795899176391007424 [1, 2, 3, 4, 6, 7, 8, 12, 14, 16, 17, 23, 24, 28, 32, 33, 34, 37, 41, 43, 46, 48, 51, 53, 56, 59, 64, 66, 68, 69, 73, 74, 77, 82, 84, 86] :=
    step r10 atom2 (by decide +kernel)
  have r12 : Covers 95 3451283242156571591798352782014848 [1, 2, 3, 4, 6, 7, 8, 11, 12, 14, 16, 17, 23, 24, 28, 32, 33, 34, 37, 41, 43, 46, 48, 51, 53, 56, 59, 64, 66, 68, 69, 73, 74, 77, 82, 84, 86, 92] :=
    step r11 atom2 (by decide +kernel)
  have r13 : Covers 95 6902566484313143183596705564029696 [1, 2, 3, 4, 6, 7, 8, 11, 12, 14, 16, 17, 22, 23, 24, 28, 32, 33, 34, 37, 41, 43, 46, 48, 51, 53, 56, 59, 64, 66, 68, 69, 73, 74, 77, 82, 84, 86, 89, 92] :=
    step r12 atom2 (by decide +kernel)
  have r14 : Covers 95 20707699452939429550790116692089088 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 28, 29, 32, 33, 34, 36, 37, 41, 42, 43, 46, 48, 49, 51, 53, 56, 58, 59, 62, 64, 66, 68, 69, 72, 73, 74, 77, 82, 84, 86, 89, 92] :=
    step r13 atom3 (by decide +kernel)
  have r15 : Covers 95 199270191835636130567253292927973293824 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 32, 33, 34, 36, 37, 41, 42, 43, 46, 48, 49, 51, 52, 53, 56, 58, 59, 62, 64, 66, 68, 69, 72, 73, 74, 77, 82, 84, 86, 89, 92] :=
    step r14 atom9623 (by decide +kernel)
  have r16 : Covers 95 12936421583777661960295516523591098261760256 [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 32, 33, 34, 36, 37, 41, 42, 43, 44, 46, 48, 49, 51, 52, 53, 56, 58, 59, 62, 64, 66, 68, 69, 72, 73, 74, 77, 81, 82, 83, 84, 86, 88, 89, 92] :=
    step r15 atom64919 (by decide +kernel)
  exact exclude r16 (by decide +kernel)

-- Shift 24: 4x - n = 99.
private theorem fail24 : ∀ y z, ¬ Solution target 29986345777 y z := by
  have r0 : Covers 99 1 [1] := coversOne (by decide)
  have r1 : Covers 99 119945383009 [1, 34] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 99 6357105299477 [1, 20, 34, 53] :=
    step r1 atom53 (by decide +kernel)
  have r3 : Covers 99 1799060799751991 [1, 17, 19, 20, 34, 50, 53, 85] :=
    step r2 atom283 (by decide +kernel)
  have r4 : Covers 99 3596723729262574702993 [1, 10, 17, 19, 20, 26, 34, 43, 50, 53, 58, 59, 83, 85, 91] :=
    step r3 atom1999223 (by decide +kernel)
  have r5 : Covers 99 431410405283958343879969803645937 [1, 10, 17, 19, 20, 25, 26, 34, 43, 50, 52, 53, 58, 59, 67, 76, 83, 85, 86, 91, 92] :=
    step r4 atom119945383009 (by decide +kernel)
  have r6 : Covers 99 22864751480049792225638399593234661 [1, 2, 4, 5, 10, 17, 19, 20, 25, 26, 34, 35, 37, 38, 43, 50, 52, 53, 58, 59, 67, 68, 70, 71, 76, 83, 85, 86, 91, 92] :=
    step r5 atom53 (by decide +kernel)
  have r7 : Covers 99 6470724668854091199855667084885409063 [1, 2, 4, 5, 10, 13, 17, 19, 20, 25, 26, 29, 31, 32, 34, 35, 37, 38, 43, 46, 50, 52, 53, 58, 59, 62, 64, 65, 67, 68, 70, 71, 76, 79, 83, 85, 86, 91, 92, 95, 97, 98] :=
    step r6 atom283 (by decide +kernel)
  have r8 : Covers 99 12936421584640482770849046316445862163158049 [1, 2, 4, 5, 10, 13, 16, 17, 19, 20, 23, 25, 26, 29, 31, 32, 34, 35, 37, 38, 43, 46, 49, 50, 52, 53, 56, 58, 59, 62, 64, 65, 67, 68, 70, 71, 76, 79, 82, 83, 85, 86, 89, 91, 92, 95, 97, 98] :=
    step r7 atom1999223 (by decide +kernel)
  exact exclude r8 (by decide +kernel)

-- Shift 25: 4x - n = 103.
private theorem fail25 : ∀ y z, ¬ Solution target 29986345778 y z := by
  have r0 : Covers 103 1 [1] := coversOne (by decide)
  have r1 : Covers 103 119945383009 [1, 66] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 103 239890766018 [1, 2, 29, 66] :=
    step r1 atom2 (by decide +kernel)
  have r3 : Covers 103 501131810211602 [1, 2, 17, 29, 58, 60, 66] :=
    step r2 atom2089 (by decide +kernel)
  have r4 : Covers 103 3596723729382520086002 [1, 2, 13, 17, 29, 34, 58, 59, 60, 66, 68, 81] :=
    step r3 atom7177201 (by decide +kernel)
  have r5 : Covers 103 431410405298345238785145509540018 [1, 2, 13, 17, 29, 30, 34, 46, 58, 59, 60, 66, 68, 81, 83, 92, 93] :=
    step r4 atom119945383009 (by decide +kernel)
  have r6 : Covers 103 862820810596690477570291019080036 [1, 2, 4, 13, 15, 17, 26, 29, 30, 33, 34, 46, 58, 59, 60, 63, 66, 68, 81, 83, 92, 93] :=
    step r5 atom2 (by decide +kernel)
  have r7 : Covers 103 1802432673336486407644337938858195204 [1, 2, 4, 13, 15, 17, 19, 23, 26, 29, 30, 33, 34, 38, 46, 58, 59, 60, 63, 66, 68, 76, 81, 83, 92, 93, 98] :=
    step r6 atom2089 (by decide +kernel)
  have r8 : Covers 103 12936421585503303581431349899110977476344004 [1, 2, 4, 13, 15, 17, 19, 23, 26, 29, 30, 33, 34, 38, 41, 46, 49, 58, 59, 60, 63, 66, 68, 72, 76, 81, 82, 83, 92, 93, 98] :=
    step r7 atom7177201 (by decide +kernel)
  exact exclude r8 (by decide +kernel)

-- Shift 26: 4x - n = 107.
private theorem fail26 : ∀ y z, ¬ Solution target 29986345779 y z := by
  have r0 : Covers 107 1 [1] := coversOne (by decide)
  have r1 : Covers 107 119945383009 [1, 100] :=
    step r0 atom119945383009 (by decide +kernel)
  have r2 : Covers 107 359836149027 [1, 3, 86, 100] :=
    step r1 atom3 (by decide +kernel)
  have r3 : Covers 107 4677869937351 [1, 3, 13, 16, 39, 48, 86, 100] :=
    step r2 atom13 (by decide +kernel)
  have r4 : Covers 107 219859887055497 [1, 3, 9, 13, 14, 16, 34, 39, 47, 48, 76, 83, 86, 99, 100] :=
    step r3 atom47 (by decide +kernel)
  have r5 : Covers 107 13411453110385317 [1, 3, 9, 13, 14, 16, 25, 34, 35, 39, 41, 44, 47, 48, 61, 76, 83, 85, 86, 99, 100, 105] :=
    step r4 atom61 (by decide +kernel)
  have r6 : Covers 107 3124868574719778861 [1, 3, 4, 9, 10, 13, 14, 16, 19, 23, 25, 29, 30, 33, 34, 35, 37, 39, 41, 44, 47, 48, 52, 53, 56, 57, 61, 62, 64, 69, 76, 79, 81, 83, 85, 86, 87, 89, 90, 99, 100, 105] :=
    step r5 atom233 (by decide +kernel)
  have r7 : Covers 107 3596723729502465469011 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r6 atom1151 (by decide +kernel)
  have r8 : Covers 107 431410405312732133690321215434099 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r7 atom119945383009 (by decide +kernel)
  have r9 : Covers 107 1294231215938196401070963646302297 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r8 atom3 (by decide +kernel)
  have r10 : Covers 107 16825005807196553213922527401929861 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r9 atom13 (by decide +kernel)
  have r11 : Covers 107 790775272938238001054358787890703467 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r10 atom47 (by decide +kernel)
  have r12 : Covers 107 48237291649232518064315886061332911487 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r11 atom61 (by decide +kernel)
  have r13 : Covers 107 11239288954271176708985601452290568376471 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r12 atom233 (by decide +kernel)
  have r14 : Covers 107 12936421586366124392042427271586444201318121 [1, 3, 4, 9, 10, 11, 12, 13, 14, 16, 19, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 52, 53, 56, 57, 61, 62, 64, 69, 75, 76, 79, 81, 83, 85, 86, 87, 89, 90, 92, 99, 100, 101, 102, 105] :=
    step r13 atom1151 (by decide +kernel)
  exact exclude r14 (by decide +kernel)

/-- This one number needs all 28 attempts. Earlier x means x below the
    smallest denominator in the displayed solution, with no bound on y or z. -/
theorem minimal : ∀ x y z : Nat, Solution target x y z → 29986345780 ≤ x := by
  intro x y z hs
  have lo := lowerBound (n := target) (by decide +kernel) hs
  unfold target at lo
  have ne0 : x ≠ 29986345753 := by intro e; subst x; exact fail0 y z hs
  have ne1 : x ≠ 29986345754 := by intro e; subst x; exact fail1 y z hs
  have ne2 : x ≠ 29986345755 := by intro e; subst x; exact fail2 y z hs
  have ne3 : x ≠ 29986345756 := by intro e; subst x; exact fail3 y z hs
  have ne4 : x ≠ 29986345757 := by intro e; subst x; exact fail4 y z hs
  have ne5 : x ≠ 29986345758 := by intro e; subst x; exact fail5 y z hs
  have ne6 : x ≠ 29986345759 := by intro e; subst x; exact fail6 y z hs
  have ne7 : x ≠ 29986345760 := by intro e; subst x; exact fail7 y z hs
  have ne8 : x ≠ 29986345761 := by intro e; subst x; exact fail8 y z hs
  have ne9 : x ≠ 29986345762 := by intro e; subst x; exact fail9 y z hs
  have ne10 : x ≠ 29986345763 := by intro e; subst x; exact fail10 y z hs
  have ne11 : x ≠ 29986345764 := by intro e; subst x; exact fail11 y z hs
  have ne12 : x ≠ 29986345765 := by intro e; subst x; exact fail12 y z hs
  have ne13 : x ≠ 29986345766 := by intro e; subst x; exact fail13 y z hs
  have ne14 : x ≠ 29986345767 := by intro e; subst x; exact fail14 y z hs
  have ne15 : x ≠ 29986345768 := by intro e; subst x; exact fail15 y z hs
  have ne16 : x ≠ 29986345769 := by intro e; subst x; exact fail16 y z hs
  have ne17 : x ≠ 29986345770 := by intro e; subst x; exact fail17 y z hs
  have ne18 : x ≠ 29986345771 := by intro e; subst x; exact fail18 y z hs
  have ne19 : x ≠ 29986345772 := by intro e; subst x; exact fail19 y z hs
  have ne20 : x ≠ 29986345773 := by intro e; subst x; exact fail20 y z hs
  have ne21 : x ≠ 29986345774 := by intro e; subst x; exact fail21 y z hs
  have ne22 : x ≠ 29986345775 := by intro e; subst x; exact fail22 y z hs
  have ne23 : x ≠ 29986345776 := by intro e; subst x; exact fail23 y z hs
  have ne24 : x ≠ 29986345777 := by intro e; subst x; exact fail24 y z hs
  have ne25 : x ≠ 29986345778 := by intro e; subst x; exact fail25 y z hs
  have ne26 : x ≠ 29986345779 := by intro e; subst x; exact fail26 y z hs
  omega

theorem exactMinimum :
    (∃ y z, Solution target ((target+3)/4 + 27) y z) ∧
    ∀ x y z, Solution target x y z → (target+3)/4 + 27 ≤ x := by
  rw [exactOffset]
  exact ⟨⟨_, _, witness⟩, minimal⟩


/-- An explicit primality statement, without a Mathlib dependency. -/
theorem targetPrime : 2 ≤ target ∧ ∀ d : Nat, d ∣ target → d = 1 ∨ d = target :=
  ⟨by decide +kernel, atom119945383009⟩

/-- The 27-consecutive-denominator shortcut is false, even for
    primes congruent to 1 modulo 24. This is not a disproof of
    Erdős–Straus, which imposes no such restriction on x. -/
theorem noUniversal27 :
    ¬ (∀ p : Nat, 2 ≤ p → (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) →
       p % 24 = 1 → ∃ x y z : Nat, Solution p x y z ∧ x < (p+3)/4 + 27) := by
  intro h
  obtain ⟨x, y, z, hs, hlt⟩ := h target targetPrime.1 targetPrime.2 (by decide +kernel)
  exact Nat.not_lt_of_ge (exactMinimum.2 x y z hs) hlt

#print axioms targetPrime
#print axioms noUniversal27

#print axioms witness
#print axioms exactMinimum
end ESCertificate

