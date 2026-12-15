import TypeIIDescent
/-!
Conditional search bounds for the Erdős–Straus Type II parametrization.
These do not assert that a Type II witness exists. See Dahan, arXiv:2608.24035,
Theorems 2.12 and 3.9, for the related modulator bound and the witness
parametrization, and Elsholtz–Tao, Lemma 2.7, for size estimates.
Here R is the divisor modulus, not the shift or modulator.
-/
namespace TypeIIDescent

/-- At shift 3, any divisor d ≡ 5 mod 6 of (p+3)/4 gives an explicit
replacement witness with first parameter 1. Its modulus S satisfies
3S = p + 4H, where H = (p+3)/(4d). -/

theorem shiftThreeWitness {p d H : Nat} (eq : p+3 = 4*d*H)
    (mod : d%6 = 5) : ∃ S, Witness p S ∧ 3*S = p+4*H := by
  let t := (d+1)/3
  have ht : 3*t = d+1 := by unfold t; omega
  have Hp : 0 < H := Nat.pos_of_ne_zero (by intro z; simp [z] at eq)
  let S := 4*1*t*H-1
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4*1) (show 0 < t by omega)) Hp
  have hs : S+1 = 4*1*t*H := by unfold S; omega
  have hwd : p*t+1 = S*d := by
    have h : (p+3)*t = (S+1)*d := by rw [eq,hs,Nat.mul_one]; ac_rfl
    rw [Nat.add_mul,Nat.add_mul S,Nat.one_mul,ht] at h
    omega
  refine ⟨S,⟨1,t,H,hs,d,hwd⟩,?_⟩

  have aux : 3*(S+1) = (p+3)+4*H := by
    calc
      _ = 4*(3*t)*H := by rw [hs,Nat.mul_one]; ac_rfl
      _ = 4*(d+1)*H := by rw [ht]
      _ = _ := by rw [eq,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

/-- The complementary divisor also has residue 5 mod 6, so choose
the larger divisor for d and the smaller one for H. -/
private theorem cofactorShift {p R d H k : Nat} (eq : p+3 = 4*d*H)
    (h24 : p = 24*k+1) (mod : d%6 = 5) (least : ∀ S, Witness p S → R ≤ S) :
    5*R ≤ 2*p+1 ∧ ∃ b : Nat, 3*R ≤ p+4*b ∧ 4*b*b ≤ p+3 := by
  obtain ⟨S,w,seq⟩ := shiftThreeWitness eq mod
  have a : 3*R ≤ p+4*H := by have := least S w; omega
  have tmp : 4*(d*H) = p+3 := by rw [← Nat.mul_assoc,eq]
  have dh : d*H = 6*k+1 := by omega
  have val : (d*H)%6 = 1 := by omega
  rw [Nat.mul_mod,mod] at val
  have mh : H%6=5 := by omega
  have eq2 : p+3 = 4*H*d := eq.trans (by ac_rfl)
  obtain ⟨T,w2,teq⟩ := shiftThreeWitness eq2 mh
  have ah : 3*R ≤ p+4*d := by have := least T w2; omega
  have bnd : 20*H ≤ p+3 := by
    have step := Nat.mul_le_mul_right H (show 20 ≤ 4*d by omega)
    omega
  refine ⟨by omega, ?_⟩
  by_cases le : H ≤ d
  · exact ⟨H,a,Nat.le_trans (Nat.mul_le_mul_left (4*H) le) (Nat.le_of_eq eq2.symm)⟩
  · exact ⟨d,ah,Nat.le_trans (Nat.mul_le_mul_left (4*d) (show d ≤ H by omega)) (Nat.le_of_eq eq.symm)⟩

/-- A large least modulus forces a divisor of the shift-3 numerator.
This separates a direct divisor test from a shorter scan. -/
theorem shiftDichotomy {p a t h R k : Nat} (h24 : p = 24*k+1) (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S) :
    (∃ d H : Nat, p+3 = 4*d*H ∧ d%6 = 5) ∨ 7*R ≤ 2*p+7 := by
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
  by_cases hit : p+3 = 4*(a*h*v)
  · have sum : 3*t = a+v := by
      rw [← hit,Nat.add_mul] at key
      omega
    have odd : a*h*v = 6*k+1 := by omega
    have da : a ∣ 6*k+1 := ⟨h*v,by rw [← odd]; ac_rfl⟩
    have dv : v ∣ 6*k+1 := ⟨a*h,by rw [← odd]; ac_rfl⟩
    have un : ∀ x, x ∣ 6*k+1 → x%6=1 ∨ x%6=5 := by
      intro x dx
      have no2 : ¬ 2 ∣ x := by intro c; have := Nat.dvd_trans c dx; omega
      have no3 : ¬ 3 ∣ x := by intro c; have := Nat.dvd_trans c dx; omega
      omega
    have ua := un a da
    have uv := un v dv
    rcases (show a%6=5 ∨ v%6=5 by omega) with ra | rv
    · exact .inl ⟨a,h*v,hit.trans (by ac_rfl),ra⟩
    · exact .inl ⟨v,a*h,hit.trans (by ac_rfl),rv⟩
  · have lb := Nat.mul_le_mul_right t (show p+7 ≤ 4*(a*h*v) by omega)
    rw [Nat.add_mul] at lb
    have atv := Nat.mul_le_mul_left p (show 7*t ≤ 2*v by omega)
    have b : 7*R ≤ 2*p + 7 := by
      apply Nat.le_of_mul_le_mul_right _ vp
      calc
        _ = 7*(R*v) := by ac_rfl
        _ = p*(7*t)+7*a := by rw [← hv,Nat.mul_add]; ac_rfl
        _ ≤ p*(2*v)+7*v := Nat.add_le_add atv (Nat.mul_le_mul_left _ av)
        _ = _ := by rw [Nat.add_mul]; ac_rfl
    exact .inr b

/-- On inputs congruent to 1 modulo 24 the smallest witness modulus
satisfies 5R ≤ 2p+1 and 3R ≤ p+2√(p+3), the latter expressed using
an integral auxiliary b. Primality is not required. -/
theorem cutoffSharp {p a t h R k : Nat} (h24 : p = 24*k+1) (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S) :
    5*R ≤ 2*p+1 ∧ ∃ b : Nat, 3*R ≤ p+4*b ∧ 4*b*b ≤ p+3 := by
  rcases shiftDichotomy h24 old w least with ⟨d,H,eq,mod⟩ | b
  · exact cofactorShift eq h24 mod least
  · have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
    have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at old)
    have tp := Nat.mul_le_mul_left (4*a*h) (show 1 ≤ t by omega)
    have positive := Nat.mul_pos ha hh
    have atle : 4*(a*h)*1 ≤ R+1 := by
      rw [old]
      rw [Nat.mul_assoc 4 a h] at tp
      exact Nat.le_trans tp (Nat.le_of_eq (by ac_rfl))
    exact ⟨by omega, 1, by omega, by omega⟩

/-- Exact restricted search: the bounds and the three forbidden residue
tests can all be enforced at the same witness, without losing a solution. -/
theorem sharpCriterion {p k : Nat} (h24 : p = 24*k+1) :
    (∃ R, Witness p R) ↔
    ∃ R a t h : Nat, R+1 = 4*a*t*h ∧ R ∣ p*t+a ∧
      5*R ≤ 2*p+1 ∧ (∃ b : Nat, 3*R ≤ p+4*b ∧ 4*b*b ≤ p+3) ∧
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
        obtain ⟨lin,sq⟩ := cutoffSharp h24 old cond least
        exact ⟨R,a,t,h,old,cond,lin,sq,smallerFactor old cond least,
          fun _ factor proper => minimal old cond least factor proper⟩
  · rintro ⟨R,a,t,h,old,w,_⟩
    exact ⟨R,a,t,h,old,w⟩

/-- A factor test for (p+3)/4 followed by a short modulus scan is
equivalent to unrestricted Type II witness existence. -/
theorem splitSearch {p k : Nat} (h24 : p = 24*k+1) :
    (∃ R, Witness p R) ↔
    (∃ d H : Nat, p+3 = 4*d*H ∧ d%6 = 5) ∨ (∃ R, Witness p R ∧ 7*R ≤ 2*p+7) := by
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
        rcases shiftDichotomy h24 old cond least with hit | small
        · exact .inl hit
        · exact .inr ⟨R,⟨a,t,h,old,cond⟩,small⟩
  · rintro (⟨d,H,eq,mod⟩ | ⟨R,w,_⟩)
    · obtain ⟨S,w,_⟩ := shiftThreeWitness eq mod
      exact ⟨S,w⟩
    · exact ⟨R,w⟩
#print axioms shiftThreeWitness
#print axioms shiftDichotomy
#print axioms splitSearch
#print axioms cutoffSharp
#print axioms sharpCriterion
end TypeIIDescent
