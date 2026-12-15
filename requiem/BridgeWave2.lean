import TwoChannels
import TypeIIDescent

/-!
# Connecting the two witness systems

The Type II construction is not an independent third family of certificates:
it exactly matches the part of the direct channel in which the common
factor s is a multiple of the input p. This is an existence equivalence
between parameter systems, NOT an assertion that either exists for every p.
No primality or coprimality is imposed.
-/
namespace ES242

/-- A definitional cross-check with the original, positive-denominator target. -/
theorem typeII_holds {p R : Nat} (hp : 0 < p)
    (w : TypeIIDescent.Witness p R) : Holds p :=
  TypeIIDescent.denominators hp w

/-- Direct certificates with p dividing the common scale. We record positivity
of q explicitly, although already forced by the final equation. -/
def SharedDirect (p : Nat) : Prop :=
  ∃ x q s t b k : Nat, 0 < x ∧ 0 < q ∧ 0 < s ∧ 0 < t ∧ 0 < b ∧ 0 < k ∧
    p ∣ s ∧ 4*x = p+q ∧ p*x = s*t*b ∧ t+b = q*k

theorem sharedDirect_holds {p : Nat} (d : SharedDirect p) : Holds p := by
  obtain ⟨x,q,s,t,b,k,hx,_,hs,ht,hb,hk,_,shift,n,add⟩ := d
  exact channelDirect hx hs ht hb hk shift n add

/-- With v = (p*t+a)/R, take x=a*v*h, s=p*h and the factors a,v.
In the other direction, s=p*h gives x=h*a*v; the modulus is 4*a*k*h-1. -/
theorem typeII_iff_sharedDirect {p : Nat} (hp : 0 < p) :
    (∃ R : Nat, TypeIIDescent.Witness p R) ↔ SharedDirect p := by
  constructor
  · rintro ⟨R,a,t,h,eq,v,div⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h0; simp [h0] at eq)
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro h0; simp [h0] at eq)
    have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at eq)
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at div; omega)
    let x := a*v*h
    have key : 4*x*t = p*t+a+v := by
      calc
        4*x*t = (4*a*t*h)*v := by dsimp [x]; ac_rfl
        _ = _ := by rw [← eq, Nat.add_mul, Nat.one_mul, ← div]
    have gt : p < 4*x := Nat.lt_of_mul_lt_mul_right (a := t) (by omega)
    let q := 4*x - p
    have shift : 4*x = p+q := by dsimp [q]; omega
    refine ⟨x,q,p*h,a,v,t,Nat.mul_pos (Nat.mul_pos ha hv) hh,
      by dsimp [q]; omega,Nat.mul_pos hp hh,ha,hv,ht,⟨h,rfl⟩,shift,?_,?_⟩
    · dsimp [x]; ac_rfl
    · rw [shift,Nat.add_mul] at key
      omega
  · rintro ⟨x,q,s,a,v,k,_,_,hs,ha,_,hk,⟨h,sh⟩,shift,n,add⟩
    have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [sh,h0] at hs)
    have xe : x = h*a*v := Nat.eq_of_mul_eq_mul_left hp (n.trans (by rw [sh]; ac_rfl))
    have pos : 0 < 4*a*k*h := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) hk) hh
    let R := 4*a*k*h - 1
    have eq : R+1 = 4*a*k*h := by dsimp [R]; omega
    refine ⟨R,a,k,h,eq,v,?_⟩
    have key : R*v+v = p*k+(a+v) := by
      calc
        R*v+v = (R+1)*v := by rw [Nat.add_mul,Nat.one_mul]
        _ = 4*x*k := by rw [eq,xe]; ac_rfl
        _ = _ := by rw [shift,Nat.add_mul,add]
    omega

/-- A second route to the target that does not call
TypeIIDescent.denominators. -/
theorem typeII_via_direct {p R : Nat} (hp : 0 < p)
    (w : TypeIIDescent.Witness p R) : Holds p :=
  sharedDirect_holds ((typeII_iff_sharedDirect hp).mp ⟨R,w⟩)

#print axioms typeII_holds
#print axioms sharedDirect_holds
#print axioms typeII_iff_sharedDirect
#print axioms typeII_via_direct
end ES242

namespace ES242

private theorem cancelFactor {a b c : Nat} (hg : Nat.gcd a b = 1) (h : a ∣ b*c) : a ∣ c := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul,hg,Nat.one_mul] at h
  exact h

/-- Type II target shape, stated using the original Witness predicate.
The remaining denominator x must satisfy x < p because both others are ≥ p. -/
def TwoMultiples (p : Nat) : Prop :=
  ∃ x y z : Nat, Witness p x (p*y) (p*z)

theorem sharedDirect_twoMultiples {p : Nat} (d : SharedDirect p) : TwoMultiples p := by
  obtain ⟨x,q,s,t,b,k,hx,_,hs,ht,hb,hk,⟨h,sh⟩,shift,n,add⟩ := d
  have w : Witness p x (s*t*k) (s*b*k) := by
    refine ⟨hx,Nat.mul_pos (Nat.mul_pos hs ht) hk,Nat.mul_pos (Nat.mul_pos hs hb) hk,?_⟩
    have residual : q*(s*t*k)*(s*b*k) = p*x*(s*t*k+s*b*k) := by
      rw [n]; exact ratioSplit s t b q k add
    rw [shift, Nat.add_mul, Nat.add_mul,residual]
    simp only [Nat.mul_add]
    ac_rfl
  refine ⟨x,h*t*k,h*b*k,?_⟩
  rw [show p*(h*t*k)=s*t*k by rw [sh]; ac_rfl,show p*(h*b*k)=s*b*k by rw [sh]; ac_rfl]
  exact w

theorem twoMultiples_sharedDirect {p : Nat} (hp : IsPrime p) (w : TwoMultiples p) :
    SharedDirect p := by
  rcases w with ⟨x,y,z,hx,hpy,hpz,eq⟩
  have pp : 0 < p := Nat.lt_of_succ_lt hp.1
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at hpy)
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro h; simp [h] at hpz)
  have id : 4*x*(y*z) = p*(y*z)+x*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp pp)
    calc
      _ = 4*x*(p*y)*(p*z) := by ac_rfl
      _ = _ := by rw [eq]; simp only [Nat.mul_add]; ac_rfl
  have yz := Nat.mul_pos hy hz
  have upper : y+z ≤ 2*(y*z) := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right y hz) (Nat.le_mul_of_pos_left z hy)
  have xbound : x < p := by
    have ub := Nat.mul_le_mul_left x upper
    rw [show x*(2*(y*z))=2*(x*(y*z)) by ac_rfl] at ub
    rw [show 4*x*(y*z)=4*(x*(y*z)) by ac_rfl] at id
    have ub2 : 2*x ≤ p := Nat.le_of_mul_le_mul_right
      (show 2*x*(y*z) ≤ p*(y*z) by rw [Nat.mul_assoc]; omega) yz
    omega
  have shift : p < 4*x := Nat.lt_of_mul_lt_mul_right (a:=y*z) (by
    rw [id]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hx (Nat.add_pos_left hy _)))
  let q := 4*x-p
  have sh : 4*x = p+q := by dsimp [q]; omega
  let d := Nat.gcd y z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z hy
  obtain ⟨a,ya⟩ : d ∣ y := Nat.gcd_dvd_left y z
  obtain ⟨v,zv⟩ : d ∣ z := Nat.gcd_dvd_right y z
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at ya; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at zv; omega)
  have cop : Nat.gcd a v = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left,← ya,← zv,Nat.mul_one]
  have red : q*d*(a*v) = x*(a+v) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      _ = q*(y*z) := by rw [ya,zv]; ac_rfl
      _ = x*(y+z) := by rw [sh,Nat.add_mul] at id; omega
      _ = _ := by rw [ya,zv,←Nat.mul_add]; ac_rfl
  have acop : Nat.gcd (a+v) a = 1 := by rw [Nat.gcd_self_add_left,Nat.gcd_comm,cop]
  have vcop : Nat.gcd (a+v) v = 1 := by rw [Nat.gcd_add_self_left,cop]
  have prodcop : Nat.gcd (a*v) (a+v) = 1 := by
    rw [Nat.gcd_comm,Nat.gcd_mul_right_right_of_gcd_eq_one acop,vcop]
  obtain ⟨h,xh⟩ : a*v ∣ x := cancelFactor prodcop (by rw [Nat.mul_comm (a+v) x,←red]; exact Nat.dvd_mul_left _ _)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at xh; omega)
  have hlt : h < p := Nat.lt_of_le_of_lt (xh.symm ▸ Nat.le_mul_of_pos_left h (Nat.mul_pos ha hv) : h ≤ x) xbound
  have copph : Nat.gcd h p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right h p) with hg | hg
    · exact hg
    · have bad := Nat.gcd_dvd_left h p
      rw [hg] at bad
      exact False.elim (Nat.not_le_of_gt hlt (Nat.le_of_dvd hh bad))
  have qd : q*d = h*(a+v) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hv)
    rw [Nat.mul_comm (a*v) (q*d),red,xh,Nat.mul_assoc]
  have pd : h ∣ p*d := by
    have lhs : h ∣ 4*x*d := by rw [xh]; exact ⟨4*a*v*d, by ac_rfl⟩
    rw [sh,Nat.add_mul,qd] at lhs
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right h (a+v))).mpr lhs
  obtain ⟨k,dk⟩ := cancelFactor copph pd
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at dk; omega)
  refine ⟨x,q,p*h,a,v,k,hx,by dsimp [q]; omega,Nat.mul_pos pp hh,ha,hv,hk,⟨h,rfl⟩,sh,?_,?_⟩
  · rw [xh]; ac_rfl
  · apply Nat.eq_of_mul_eq_mul_left hh
    rw [←qd,dk]; ac_rfl

theorem typeII_iff_twoMultiples {p : Nat} (hp : IsPrime p) :
    (∃ R : Nat, TypeIIDescent.Witness p R) ↔ TwoMultiples p :=
  (typeII_iff_sharedDirect (Nat.lt_of_succ_lt hp.1)).trans
    ⟨sharedDirect_twoMultiples,twoMultiples_sharedDirect hp⟩

#print axioms sharedDirect_twoMultiples
#print axioms twoMultiples_sharedDirect
#print axioms typeII_iff_twoMultiples
end ES242
