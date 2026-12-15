import Std

/-! Divisor descent in the Type II parametrization.
A witness at modulus R consists of natural a,t,h with
  R + 1 = 4*a*t*h    and    R ∣ p*t+a.
Positivity of the parameters follows automatically from the equality.
No claim that a witness exists for every p is made here.
-/
namespace TypeIIDescent

def Witness (p R : Nat) : Prop :=
  ∃ a t h : Nat, R + 1 = 4*a*t*h ∧ R ∣ p*t+a

/-- Reduce any one affine parameter of a modular witness. -/
theorem affine {R Q M x y A B : Nat}
    (factor : Q ∣ R) (old : R + 1 = M*x) (new : Q + 1 = M*y)
    (w : R ∣ A*x+B) : Q ∣ A*y+B := by
  have start := Nat.dvd_trans factor w
  have left : Q ∣ M*(A*x+B) + Q*A :=
    Nat.dvd_add (Nat.dvd_trans start (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have aux : M*(A*x+B) + Q*A = M*(A*y+B) + R*A := by
    have orig : M*(A*x) = R*A + A := by
      calc M*(A*x) = (M*x)*A := by ac_rfl
           _ = R*A + A := by rw [← old, Nat.add_mul, Nat.one_mul]
    have tgt : M*(A*y) = Q*A + A := by
      calc M*(A*y) = (M*y)*A := by ac_rfl
           _ = Q*A + A := by rw [← new, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add, Nat.mul_add M (A*y), orig, tgt]
    ac_rfl
  rw [aux] at left
  have mid := (Nat.dvd_add_iff_left (Nat.dvd_trans factor (Nat.dvd_mul_right R A))).mpr left
  have fin := Nat.dvd_trans mid (Nat.dvd_mul_left _ y)
  rw [← Nat.mul_assoc, Nat.mul_comm y M, ← new, Nat.add_mul, Nat.one_mul] at fin
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr fin

/-- If a proper divisor Q of R is also minus one modulo any one of
the three fixed parameter-pair products times 4, R is not minimal. -/
theorem descent {p a t h R Q : Nat} (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (factor : Q ∣ R)
    (residue : (4*a*t ∣ Q+1) ∨ (4*a*h ∣ Q+1) ∨ (4*t*h ∣ Q+1)) :
    Witness p Q := by
  rcases residue with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨a,t,k,hk,Nat.dvd_trans factor w⟩
  · have prev : R+1 = 4*a*h*t := old.trans (by ac_rfl)
    exact ⟨a,k,h,hk.trans (by ac_rfl),affine factor prev hk w⟩
  · have prev : R+1 = 4*t*h*a := old.trans (by ac_rfl)
    have wa : R ∣ 1*a + p*t := by rw [Nat.one_mul, Nat.add_comm]; exact w
    have wk := affine factor prev hk wa
    rw [Nat.one_mul, Nat.add_comm] at wk
    exact ⟨k,t,h,hk.trans (by ac_rfl),wk⟩

theorem minimal {p a t h R Q : Nat} (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S)
    (factor : Q ∣ R) (proper : Q < R) :
    ¬ (4*a*t ∣ Q+1) ∧ ¬ (4*a*h ∣ Q+1) ∧ ¬ (4*t*h ∣ Q+1) := by
  have none : ¬ ((4*a*t ∣ Q+1) ∨ (4*a*h ∣ Q+1) ∨ (4*t*h ∣ Q+1)) :=
    fun r => Nat.not_le_of_lt proper (least Q (descent old w factor r))
  exact ⟨fun h1 => none (.inl h1),fun h2 => none (.inr (.inl h2)),fun h3 => none (.inr (.inr h3))⟩


/-- If a factor d congruent to one modulo M is dropped, the
remaining factor keeps residue minus one modulo M. -/
theorem peel {R Q M d : Nat} (split : R = Q*d) (prev : M ∣ R+1)
    (res : ∃ u, d = 1+M*u) : M ∣ Q+1 := by
  obtain ⟨u,hu⟩ := res
  have id : R+1 = Q+1 + (M*u)*Q := by
    rw [split, hu, Nat.mul_add, Nat.mul_one, Nat.mul_comm Q (M*u)]
    ac_rfl
  rw [id] at prev
  exact (Nat.dvd_add_iff_left (Nat.dvd_trans (Nat.dvd_mul_right M u)
      (Nat.dvd_mul_right _ Q))).mpr prev

/-- Every factor d whose removal leaves a proper divisor Q of a least
witness is nontrivial modulo each indicated modulus. -/
theorem noSubproduct {p a t h R Q d : Nat} (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S)
    (split : R = Q*d) (proper : Q < R) :
    (¬ ∃ u, d = 1+4*a*t*u) ∧ (¬ ∃ u, d = 1+4*a*h*u) ∧
    (¬ ∃ u, d = 1+4*t*h*u) := by
  have forbid := minimal old w least (show Q ∣ R from ⟨d,split⟩) proper
  exact ⟨fun hd => forbid.1 (peel split ⟨h,old⟩ hd),
    fun hd => forbid.2.1 (peel split ⟨t,old.trans (by ac_rfl)⟩ hd),
    fun hd => forbid.2.2 (peel split ⟨a,old.trans (by ac_rfl)⟩ hd)⟩

/-- A Type II witness supplies three actual positive integer denominators. -/
theorem denominators {p R : Nat} (positive : 0 < p) (w : Witness p R) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4*x*y*z = p*(x*y+x*z+y*z) := by
  rcases w with ⟨a,t,h,old,v,e⟩
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at e; omega)
  have key : 4*a*t*h*v = p*t+a+v := by rw [← old,Nat.add_mul,Nat.one_mul,← e]
  refine ⟨a*v*h,p*t*a*h,p*t*v*h,Nat.mul_pos (Nat.mul_pos ha hv) hh,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos positive ht) ha) hh,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos positive ht) hv) hh,?_⟩
  calc
    _ = (4*a*t*h*v)*(p*p*t*a*v*h*h) := by ac_rfl
    _ = (p*t+a+v)*(p*p*t*a*v*h*h) := by rw [key]
    _ = _ := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      ac_rfl


/-- Exact factorization form of a Type II witness: after choosing t,h
the number 4*t^2*h*p+1 has a divisor R that is -1 modulo 4*t*h. -/
theorem factorCriterion {p R : Nat} :
    Witness p R ↔ ∃ t h : Nat, (4*t*h ∣ R+1) ∧ R ∣ (4*t*h)*(p*t)+1 := by
  constructor
  · rintro ⟨a,t,h,old,w⟩
    have eq : R+1 = 4*t*h*a := old.trans (by ac_rfl)
    refine ⟨t,h,⟨a,eq⟩,?_⟩
    have aux := Nat.dvd_trans w (Nat.dvd_mul_left _ (4*t*h))
    rw [Nat.mul_add,← eq, Nat.add_comm R 1,← Nat.add_assoc] at aux
    exact (Nat.dvd_add_iff_left (Nat.dvd_refl R)).mpr aux
  · rintro ⟨t,h,⟨a,eq⟩,w⟩
    refine ⟨a,t,h,eq.trans (by ac_rfl),?_⟩
    have aux : R ∣ (4*t*h)*(p*t+a) := by
      rw [Nat.mul_add,← eq,Nat.add_comm R 1,← Nat.add_assoc]
      exact Nat.dvd_add w (Nat.dvd_refl R)
    have fin := Nat.dvd_trans aux (Nat.dvd_mul_left _ a)
    rw [← Nat.mul_assoc, Nat.mul_comm a (4*t*h), ← eq, Nat.add_mul, Nat.one_mul] at fin
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr fin

/-- At a least modulus, the complementary factor is an equally valid
Type II modulus, so the smaller-factor search suffices. -/
theorem smallerFactor {p a t h R : Nat} (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S) :
    R*R ≤ (4*t*h)*(p*t)+1 := by
  obtain ⟨v,hv⟩ := w
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hv; omega)
  have pos : 0 < 4*t*h*v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht) hh) vp
  let Q := 4*t*h*v - 1
  have eq : Q+1 = 4*t*h*v := by unfold Q; omega
  have pair : p*t+v = Q*a := by
    have aux : (Q+1)*a = (R+1)*v := by rw [eq,old]; ac_rfl
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul R,Nat.one_mul,← hv] at aux
    omega
  have le := least Q ⟨v,t,h,eq.trans (by ac_rfl),a,pair⟩
  have prod : R*Q = (4*t*h)*(p*t)+1 := by
    apply Nat.add_right_cancel (m := R)
    calc
      R*Q+R = R*(Q+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = (4*t*h)*(R*v) := by rw [eq]; ac_rfl
      _ = (4*t*h)*(p*t)+(R+1) := by rw [← hv,Nat.mul_add,old]; ac_rfl
      _ = _ := by ac_rfl
  rw [← prod]
  exact Nat.mul_le_mul_left R le


/-- No loss of solutions: if a Type II witness exists at all, one exists
that meets both the smaller-factor bound and all three residue exclusions. -/
theorem reducedCriterion (p : Nat) :
    (∃ R, Witness p R) ↔
    ∃ R a t h : Nat, R+1 = 4*a*t*h ∧ R ∣ p*t+a ∧
      R*R ≤ (4*t*h)*(p*t)+1 ∧
      (∀ Q, Q ∣ R → Q < R →
        ¬ (4*a*t ∣ Q+1) ∧ ¬ (4*a*h ∣ Q+1) ∧ ¬ (4*t*h ∣ Q+1)) := by
  constructor
  · rintro ⟨R,w⟩
    induction R using Nat.strongRecOn with
    | ind R ih =>
      by_cases smaller : ∃ S, S < R ∧ Witness p S
      · obtain ⟨S,lt,sw⟩ := smaller
        exact ih S lt sw
      · have least : ∀ S, Witness p S → R ≤ S :=
          fun S sw => Nat.le_of_not_gt (fun lt => smaller ⟨S,lt,sw⟩)
        obtain ⟨a,t,h,old,cond⟩ := w
        exact ⟨R,a,t,h,old,cond,smallerFactor old cond least,
          fun _ factor proper => minimal old cond least factor proper⟩
  · rintro ⟨R,a,t,h,old,w,_⟩
    exact ⟨R,a,t,h,old,w⟩


/-- Uniform modulus cutoff for inputs 1 modulo 4. -/
theorem cutoff {p a t h R k : Nat} (hp : p = 4*k+1) (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S) :
    3*R ≤ 2*p + 3 := by
  have sm := smallerFactor old w least
  obtain ⟨v,hv⟩ := w
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hv; omega)
  have aux : R*(4*t*h*v) = (4*t*h)*(p*t)+(R+1) := by
    calc _ = (4*t*h)*(R*v) := by ac_rfl
         _ = _ := by rw [← hv,Nat.mul_add,old]; ac_rfl
  have pos : 0 < R := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at hv
    omega
  have av : a ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) ht) hh)
    have eq : 4*t*h*a = R+1 := by rw [old]; ac_rfl
    rw [eq]
    apply Nat.le_of_not_gt
    intro bad
    have bl := Nat.mul_le_mul_left R (show 4*t*h*v ≤ R by omega)
    omega
  have key : 4*(a*h*v)*t = p*t+a+v := by
    calc _ = (4*a*t*h)*v := by ac_rfl
         _ = _ := by rw [← old,Nat.add_mul,Nat.one_mul,← hv]
  have lp : p < 4*(a*h*v) := by
    apply Nat.lt_of_not_ge
    intro bad
    have bl := Nat.mul_le_mul_right t bad
    omega
  have lb := Nat.mul_le_mul_right t (show p+3 ≤ 4*(a*h*v) by omega)
  rw [Nat.add_mul] at lb
  have atv := Nat.mul_le_mul_left p (show 3*t ≤ 2*v by omega)
  apply Nat.le_of_mul_le_mul_right _ vp
  calc
    _ = 3*(R*v) := by ac_rfl
    _ = p*(3*t)+3*a := by rw [← hv,Nat.mul_add]; ac_rfl
    _ ≤ p*(2*v)+3*v := Nat.add_le_add atv (Nat.mul_le_mul_left _ av)
    _ = _ := by rw [Nat.add_mul]; ac_rfl

#print axioms cutoff

#print axioms denominators
#print axioms noSubproduct
#print axioms factorCriterion
#print axioms smallerFactor
#print axioms reducedCriterion
end TypeIIDescent

