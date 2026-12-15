import Std

/-!
# Pruning a Type II divisibility witness

Everything here is conditional on the existence of an initial tuple.  We show
that a least-modulus tuple cannot contain a nontrivial divisor congruent to 1
modulo ANY one of 4at, 4ah, 4th.  No primality assumption on p is needed.
-/

namespace ES242.PruneTypeII

/-- R = 4ath - 1 is written without truncated subtraction. -/
structure Tuple (p a t h R : Nat) : Prop where
  hp : 0 < p
  ha : 0 < a
  ht : 0 < t
  hh : 0 < h
  eq : R + 1 = 4 * a * t * h
  dv : R ∣ p * t + a

variable {p a t h R Q M k l : Nat}

theorem Tuple.lower (w : Tuple p a t h R) : 3 ≤ R := by
  have h4 : 4 ≤ 4 * a * t * h := Nat.le_trans
    (Nat.le_trans (Nat.le_mul_of_pos_right 4 w.ha)
      (Nat.le_mul_of_pos_right _ w.ht)) (Nat.le_mul_of_pos_right _ w.hh)
  have := w.eq
  omega

/-- Replace k by the quotient (Q+1)/M. -/
private theorem shrink (hm : 0 < M) (eq : R + 1 = M * k)
    (lt : Q < R) (dvd : M ∣ Q + 1) :
    ∃ l, l = (Q + 1) / M ∧ 0 < l ∧ l < k ∧ Q + 1 = M * l := by
  obtain ⟨l, e⟩ := dvd
  refine ⟨l, ?_, ?_, ?_, e⟩
  · rw [e, Nat.mul_div_cancel_left l hm]
  · by_cases z : l = 0
    · rw [z, Nat.mul_zero] at e
      omega
    · omega
  · apply Nat.lt_of_mul_lt_mul_left (a := M)
    omega

/-- Cancel M modulo Q by multiplying by the explicit inverse l.
    This lets us shrink either of the two parameters occurring in p*t+a. -/
private theorem diff_dvd (eq : R + 1 = M * k) (e : Q + 1 = M * l)
    (d : Q ∣ R) : Q ∣ k - l := by
  have h1 : Q ∣ M * (k - l) := by
    rw [Nat.mul_sub, ← eq, ← e, Nat.add_sub_add_right]
    exact Nat.dvd_sub d (Nat.dvd_refl _)
  have h2 : Q ∣ (Q + 1) * (k - l) := by
    rw [e, Nat.mul_right_comm]
    exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have h3 := Nat.dvd_sub h2 (Nat.dvd_mul_right Q (k - l))
  rwa [Nat.add_sub_cancel_left] at h3

private theorem replace_linear {c b : Nat} (lt : l < k)
    (diff : Q ∣ k - l) (d : Q ∣ c * k + b) : Q ∣ c * l + b := by
  have d' := Nat.dvd_sub d (Nat.dvd_trans diff (Nat.dvd_mul_left _ c))
  have : c * k + b - c * (k - l) = c * l + b := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left c (Nat.le_of_lt lt)
    omega
  rwa [this] at d'

theorem shrink_h (w : Tuple p a t h R) (d : Q ∣ R) (lt : Q < R)
    (modQ : 4 * a * t ∣ Q + 1) :
    ∃ h', h' = (Q + 1) / (4 * a * t) ∧ h' < h ∧ Tuple p a t h' Q := by
  obtain ⟨h', e, pos, smaller, rel⟩ :=
    shrink (Nat.mul_pos (Nat.mul_pos (by decide) w.ha) w.ht) w.eq lt modQ
  exact ⟨h', e, smaller, w.hp, w.ha, w.ht, pos, rel, Nat.dvd_trans d w.dv⟩

theorem shrink_t (w : Tuple p a t h R) (d : Q ∣ R) (lt : Q < R)
    (modQ : 4 * a * h ∣ Q + 1) :
    ∃ t', t' = (Q + 1) / (4 * a * h) ∧ t' < t ∧ Tuple p a t' h Q := by
  have eq : R + 1 = 4 * a * h * t := by rw [w.eq]; ac_rfl
  obtain ⟨t', e, pos, smaller, rel⟩ :=
    shrink (Nat.mul_pos (Nat.mul_pos (by decide) w.ha) w.hh) eq lt modQ
  refine ⟨t', e, smaller, w.hp, w.ha, pos, w.hh, ?_, ?_⟩
  · rw [rel]; ac_rfl
  · exact replace_linear smaller (diff_dvd eq rel d) (Nat.dvd_trans d w.dv)

theorem shrink_a (w : Tuple p a t h R) (d : Q ∣ R) (lt : Q < R)
    (modQ : 4 * t * h ∣ Q + 1) :
    ∃ a', a' = (Q + 1) / (4 * t * h) ∧ a' < a ∧ Tuple p a' t h Q := by
  have eq : R + 1 = 4 * t * h * a := by rw [w.eq]; ac_rfl
  obtain ⟨a', e, pos, smaller, rel⟩ :=
    shrink (Nat.mul_pos (Nat.mul_pos (by decide) w.ht) w.hh) eq lt modQ
  refine ⟨a', e, smaller, w.hp, pos, w.ht, w.hh, ?_, ?_⟩
  · rw [rel]; ac_rfl
  · have dx : Q ∣ 1 * a + p * t := by
      rw [Nat.one_mul, Nat.add_comm]
      exact Nat.dvd_trans d w.dv
    have dy := replace_linear smaller (diff_dvd eq rel d) dx
    rwa [Nat.one_mul, Nat.add_comm] at dy

/-- Exclude all nonempty products of prime factors congruent to one, without
    using a choice of prime factorization or enumerating the products. -/
def Pruned (a t h R : Nat) : Prop :=
  ¬ ∃ D, 1 < D ∧ D ∣ R ∧
    (4 * a * t ∣ D - 1 ∨ 4 * a * h ∣ D - 1 ∨ 4 * t * h ∣ D - 1)

/-- Removing D leaves Q congruent to -1 modulo the same M. -/
private theorem complement {D : Nat} (pos : 0 < D) (e : R = D * Q) (hm : M ∣ R + 1)
    (hd : M ∣ D - 1) : M ∣ Q + 1 := by
  have hh := Nat.dvd_sub hm (Nat.dvd_trans hd (Nat.dvd_mul_right _ Q))
  rw [Nat.sub_mul, Nat.one_mul, ← e] at hh
  have hq := Nat.le_mul_of_pos_left Q pos
  rw [← e] at hq
  rwa [show R + 1 - (R - Q) = Q + 1 by omega] at hh

/-- When the test fails, one coordinate strictly decreases, none increase,
    and the new modulus divides the old one properly. -/
theorem descent (w : Tuple p a t h R) (bad : ¬ Pruned a t h R) :
    ∃ a' t' h' Q, a' ≤ a ∧ t' ≤ t ∧ h' ≤ h ∧ Q ∣ R ∧ Q < R ∧
      Tuple p a' t' h' Q := by
  obtain ⟨D, hd, ⟨Q, e⟩, obstruction⟩ := Classical.byContradiction bad
  have qd : Q ∣ R := e ▸ Nat.dvd_mul_left Q D
  have pos : 0 < Q := by
    have := w.lower
    by_cases z : Q = 0
    · rw [z, Nat.mul_zero] at e
      omega
    · omega
  have lt : Q < R := by
    rw [e]
    simpa using Nat.mul_lt_mul_of_pos_right hd pos
  have dpos : 0 < D := by omega
  rcases obstruction with dh | dt | da
  · obtain ⟨h', _, lh, new⟩ := shrink_h w qd lt (complement dpos e ⟨h, w.eq⟩ dh)
    exact ⟨a, t, h', Q, Nat.le_refl _, Nat.le_refl _, Nat.le_of_lt lh, qd, lt, new⟩
  · obtain ⟨t', _, lt', new⟩ := shrink_t w qd lt
      (complement dpos e ⟨t, by rw [w.eq]; ac_rfl⟩ dt)
    exact ⟨a, t', h, Q, Nat.le_refl _, Nat.le_of_lt lt', Nat.le_refl _, qd, lt, new⟩
  · obtain ⟨a', _, la, new⟩ := shrink_a w qd lt
      (complement dpos e ⟨a, by rw [w.eq]; ac_rfl⟩ da)
    exact ⟨a', t, h, Q, Nat.le_of_lt la, Nat.le_refl _, Nat.le_refl _, qd, lt, new⟩

theorem least_pruned (w : Tuple p a t h R)
    (least : ∀ a' t' h' Q, Tuple p a' t' h' Q → R ≤ Q) : Pruned a t h R := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a', t', h', Q, _, _, _, _, lt, smaller⟩ := descent w bad
  exact Nat.not_le_of_lt lt (least _ _ _ _ smaller)

/-- Descent terminates even within an arbitrary coordinatewise search box. -/
theorem prune (w : Tuple p a t h R) :
    ∃ a' t' h' Q, a' ≤ a ∧ t' ≤ t ∧ h' ≤ h ∧ Q ∣ R ∧
      Tuple p a' t' h' Q ∧ Pruned a' t' h' Q := by
  induction R using Nat.strongRecOn generalizing a t h with
  | ind R ih =>
    by_cases good : Pruned a t h R
    · exact ⟨a, t, h, R, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        Nat.dvd_refl _, w, good⟩
    obtain ⟨a', t', h', Q, la, lt, lh, qd, smaller, new⟩ := descent w good
    obtain ⟨a'', t'', h'', R', la', lt', lh', rd, final, done⟩ := ih Q smaller new
    exact ⟨a'', t'', h'', R', Nat.le_trans la' la, Nat.le_trans lt' lt,
      Nat.le_trans lh' lh, Nat.dvd_trans rd qd, final, done⟩

/-- Exact search equivalence for arbitrary bounds; not an existence assertion. -/
theorem bounded_iff (p A T H B : Nat) :
    (∃ a t h R, a ≤ A ∧ t ≤ T ∧ h ≤ H ∧ R ≤ B ∧ Tuple p a t h R) ↔
    ∃ a t h R, a ≤ A ∧ t ≤ T ∧ h ≤ H ∧ R ≤ B ∧ Tuple p a t h R ∧ Pruned a t h R := by
  constructor
  · rintro ⟨a, t, h, R, la, lt, lh, lb, w⟩
    obtain ⟨a', t', h', Q, la', lt', lh', qd, new, good⟩ := prune w
    have pos : 0 < R := by
      have := w.lower
      omega
    exact ⟨a', t', h', Q, Nat.le_trans la' la, Nat.le_trans lt' lt,
      Nat.le_trans lh' lh, Nat.le_trans (Nat.le_of_dvd pos qd) lb, new, good⟩
  · rintro ⟨a, t, h, R, la, lt, lh, lb, w, _⟩
    exact ⟨a, t, h, R, la, lt, lh, lb, w⟩

/-- The conclusion is the cross-multiplied Erdős–Straus predicate.
    For R*b = p*t+a, use x = abh, y = pbth, z = path.
    No assertion is made that all solutions admit this parametrization. -/
theorem to_solution (w : Tuple p a t h R) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  obtain ⟨b, eb⟩ := w.dv
  have hb : 0 < b := by
    by_cases hz : b = 0
    · rw [hz, Nat.mul_zero] at eb
      have := w.ha
      omega
    · omega
  have rel : 4 * a * t * h * b = p * t + a + b := by
    rw [← w.eq, Nat.add_mul, Nat.one_mul, eb]
  refine ⟨a*b*h, p*b*t*h, p*a*t*h,
    Nat.mul_pos (Nat.mul_pos w.ha hb) w.hh,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos w.hp hb) w.ht) w.hh,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos w.hp w.ha) w.ht) w.hh, ?_⟩
  calc
    _ = (p*p*a*b*t*h*h) * (4*a*t*h*b) := by ac_rfl
    _ = (p*p*a*b*t*h*h) * (p*t+a+b) := by rw [rel]
    _ = _ := by
      simp only [Nat.mul_add]
      ac_rfl

/- Branch smoke tests: 95 = 5 * 19.  Dropping 5 replaces 24 by 5.
   The arithmetic checks here do not require primality of the inputs. -/
example : Tuple 56809 1 1 5 19 := by
  have w : Tuple 56809 1 1 24 95 := by constructor <;> decide
  obtain ⟨k, e, _, new⟩ := shrink_h (Q := 19) w (by decide) (by decide) (by decide)
  subst k
  exact new

example : Tuple 74761 1 5 1 19 := by
  have w : Tuple 74761 1 24 1 95 := by constructor <;> decide
  obtain ⟨k, e, _, new⟩ := shrink_t (Q := 19) w (by decide) (by decide) (by decide)
  subst k
  exact new

example : Tuple 43201 5 1 1 19 := by
  have w : Tuple 43201 24 1 1 95 := by constructor <;> decide
  obtain ⟨k, e, _, new⟩ := shrink_a (Q := 19) w (by decide) (by decide) (by decide)
  subst k
  exact new

#print axioms shrink_h
#print axioms shrink_t
#print axioms shrink_a
#print axioms least_pruned
#print axioms prune
#print axioms bounded_iff
#print axioms to_solution

end ES242.PruneTypeII
