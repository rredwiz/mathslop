import BridgeWave2
import PAdicSplit

/-! # Prime completeness of the two parametrizations
Every prime witness can be permuted to have one multiple of p first.
If another denominator is divisible by p, use the exact Type II
characterization. Otherwise normalize the remaining two denominators
by their gcd to recover the reciprocal channel. Existence on arbitrary
prime inputs remains a hypothesis, not a conclusion.
-/
namespace ES242

def ReciprocalCertificate (p : Nat) : Prop :=
  ∃ q s t b k : Nat, 0 < q ∧ 0 < s ∧ 0 < t ∧ 0 < b ∧ 0 < k ∧
    4*(s*t*b) = q*p + 1 ∧ t+b = q*k

theorem reciprocalCertificate_holds {p : Nat} (hp : 0 < p) (w : ReciprocalCertificate p) :
    Holds p := by
  obtain ⟨_,_,_,_,_,_,hs,ht,hb,hk,n,h⟩ := w
  exact channelReciprocal hp hs ht hb hk n h

private theorem cancelCoprime {a b c : Nat} (hg : Nat.gcd a b = 1) (h : a ∣ b*c) : a ∣ c := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul,hg,Nat.one_mul] at h
  exact h

theorem extractReciprocal {p : Nat} (hp : IsPrime p) (w : OneMultiple p) :
    ReciprocalCertificate p := by
  obtain ⟨n,y,z,q,hn,hy,hz,hq,_,_,eq,rem⟩ := (oneMultiple_iff_reciprocal hp).mp w
  have sh : 4*n = q*p+1 := eq.trans (by rw [Nat.mul_comm p q])
  let d := Nat.gcd y z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z hy
  obtain ⟨a,ya⟩ : d ∣ y := Nat.gcd_dvd_left y z
  obtain ⟨v,zv⟩ : d ∣ z := Nat.gcd_dvd_right y z
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at ya; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at zv; omega)
  have cop : Nat.gcd a v = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left,← ya,← zv,Nat.mul_one]
  have red : q*d*(a*v) = n*(a+v) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      _ = q*(y*z) := by rw [ya,zv]; ac_rfl
      _ = n*(y+z) := rem
      _ = _ := by rw [ya,zv,←Nat.mul_add]; ac_rfl
  have acop : Nat.gcd (a+v) a = 1 := by rw [Nat.gcd_self_add_left,Nat.gcd_comm,cop]
  have vcop : Nat.gcd (a+v) v = 1 := by rw [Nat.gcd_add_self_left,cop]
  have prodcop : Nat.gcd (a*v) (a+v) = 1 := by
    rw [Nat.gcd_comm,Nat.gcd_mul_right_right_of_gcd_eq_one acop,vcop]
  obtain ⟨s,ns⟩ : a*v ∣ n := cancelCoprime prodcop
    (by rw [Nat.mul_comm (a+v) n,←red]; exact Nat.dvd_mul_left _ _)
  have hs : 0 < s := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at ns; omega)
  have qd : q*d = s*(a+v) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hv)
    rw [Nat.mul_comm (a*v) (q*d),red,ns,Nat.mul_assoc]
  have copqs : Nat.gcd s q = 1 := by
    have dv : Nat.gcd s q ∣ 4*n := Nat.dvd_trans (Nat.gcd_dvd_left s q)
      ⟨4*a*v,by rw [ns]; ac_rfl⟩
    rw [sh] at dv
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right
      (Nat.dvd_trans (Nat.gcd_dvd_right s q) (Nat.dvd_mul_right q p))).mpr dv)
  obtain ⟨k,dk⟩ : s ∣ d := cancelCoprime copqs ⟨_,qd⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at dk; omega)
  refine ⟨q,s,a,v,k,hq,hs,ha,hv,hk,?_,?_⟩
  · rw [←sh,ns]; ac_rfl
  · apply Nat.eq_of_mul_eq_mul_left hs
    rw [←qd,dk]; ac_rfl

/-- The constructed denominators really do have exactly one multiple of p.
The shift rules out p dividing s*t*b. If p divided k, all three denominators
would be multiples of p, which is impossible. -/
theorem reciprocal_iff_one {p : Nat} (hp : IsPrime p) :
    ReciprocalCertificate p ↔ OneMultiple p := by
  refine ⟨?_,extractReciprocal hp⟩
  rintro ⟨q,s,t,b,k,hq,hs,ht,hb,hk,sh,add⟩
  let n := s*t*b
  let y := s*t*k
  let z := s*b*k
  have pn := Nat.mul_pos (Nat.mul_pos hs ht) hb
  have py := Nat.mul_pos (Nat.mul_pos hs ht) hk
  have pz := Nat.mul_pos (Nat.mul_pos hs hb) hk
  have pp := Nat.lt_of_succ_lt hp.1
  have rem : q*(y*z) = n*(y+z) := by
    rw [← Nat.mul_assoc]
    exact ratioSplit s t b q k add
  have shift : 4*n = p*q + 1 := sh.trans (by rw [Nat.mul_comm p q])
  have h : Witness p (p*n) y z := by
    refine ⟨Nat.mul_pos pp pn,py,pz,?_⟩
    calc
      _ = p*((4*n)*(y*z)) := by ac_rfl
      _ = p*(p*(q*(y*z))+y*z) := by rw [shift,Nat.add_mul,Nat.one_mul,Nat.mul_assoc p q]
      _ = _ := by rw [rem]; simp only [Nat.mul_add]; ac_rfl
  have nk : ¬ p ∣ k := by
    rintro ⟨u,hu⟩
    exact notDividesAll h ⟨⟨n,rfl⟩,⟨s*t*u,by dsimp [y]; rw [hu]; ac_rfl⟩,
      ⟨s*b*u,by dsimp [z]; rw [hu]; ac_rfl⟩⟩
  have nn : ¬ p ∣ n := by
    intro hn
    have pd := Nat.dvd_trans hn (Nat.dvd_mul_left n 4)
    rw [shift] at pd
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_right p q)).mpr pd)
    have := hp.1
    omega
  have ny : ¬ p ∣ y := fun hy => nn
    (Nat.dvd_trans ((hp.dvdProduct hy).resolve_right nk) (Nat.dvd_mul_right (s*t) b))
  have nz : ¬ p ∣ z := fun hz => nn
    (Nat.dvd_trans ((hp.dvdProduct hz).resolve_right nk) ⟨t,by dsimp [n]; ac_rfl⟩)
  exact ⟨n,y,z,h,ny,nz⟩

theorem primeChannelsComplete {p : Nat} (hp : IsPrime p) :
    Holds p ↔ (∃ R, TypeIIDescent.Witness p R) ∨ ReciprocalCertificate p := by
  rw [holds_iff_one_or_two hp, typeII_iff_twoMultiples hp, reciprocal_iff_one hp]
  exact or_comm

theorem full_iff_primeChannels :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → Hard840 p →
      (∃ R, TypeIIDescent.Witness p R) ∨ ReciprocalCertificate p := by
  rw [iffPrime840]
  exact ⟨fun h p hp hh => (primeChannelsComplete hp).mp (h p hp hh),
    fun h p hp hh => (primeChannelsComplete hp).mpr (h p hp hh)⟩

#print axioms extractReciprocal
#print axioms reciprocal_iff_one
#print axioms primeChannelsComplete
#print axioms full_iff_primeChannels
end ES242

namespace ES242
/-- Order the two factors so that the shorter one gives a bounded search:
2*s*t*k ≤ p+1 and b is uniquely determined by s,t,k,p.
No enumeration bound on p itself is asserted. -/
theorem reciprocal_bounded {p : Nat} :
    ReciprocalCertificate p ↔
      ∃ s t k b : Nat, 0<s ∧ 0<t ∧ 0<k ∧ t≤b ∧ 2*s*t*k ≤ p+1 ∧
        (4*s*t*k-p)*b = p*t+k ∧ k ∣ t+b := by
  constructor
  · rintro ⟨q,s,t,b,k,hq,hs,ht,hb,hk,eq,add⟩
    have ordered : ∃ a v : Nat, 0<a ∧ a≤v ∧ 4*(s*a*v)=q*p+1 ∧ a+v=q*k := by
      rcases Nat.le_total t b with h | h
      · exact ⟨t,b,ht,h,eq,add⟩
      · exact ⟨b,t,hb,h,by rw [←eq]; ac_rfl,by rw [Nat.add_comm]; exact add⟩
    obtain ⟨a,v,ha,le,sh,sm⟩ := ordered
    have hv := Nat.lt_of_lt_of_le ha le
    have id : 4*s*a*v*k = p*(a+v)+k := by
      calc
        _ = (4*(s*a*v))*k := by ac_rfl
        _ = _ := by rw [sh,sm,Nat.add_mul,Nat.one_mul]; ac_rfl
    refine ⟨s,a,k,v,hs,ha,hk,le,?_,?_,⟨q,sm.trans (Nat.mul_comm q k)⟩⟩
    · have kl : k ≤ a+v := by rw [sm]; exact Nat.le_mul_of_pos_left _ hq
      have h1 := Nat.mul_le_mul_left p (show a+v ≤ 2*v by omega)
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0<2) hv)
      rw [show 2*s*a*k*(2*v) = 4*s*a*v*k by
        rw [show (4:Nat)=2*2 by decide]; ac_rfl, Nat.add_mul,Nat.one_mul]
      omega
    · rw [Nat.sub_mul,show 4*s*a*k*v=4*s*a*v*k by ac_rfl,id,Nat.mul_add]
      omega
  · rintro ⟨s,t,k,b,hs,ht,hk,le,_,ed,q,hd⟩
    have hq : 0 < q := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at hd; omega)
    refine ⟨q,s,t,b,k,hq,hs,ht,Nat.lt_of_lt_of_le ht le,hk,?_,hd.trans (Nat.mul_comm k q)⟩
    rw [Nat.sub_mul] at ed
    apply Nat.mul_right_cancel hk
    calc
      _ = 4*s*t*k*b := by ac_rfl
      _ = p*t+p*b+k := by omega
      _ = p*(t+b)+k := by rw [Nat.mul_add]
      _ = _ := by rw [hd,Nat.add_mul,Nat.one_mul]; ac_rfl
#print axioms reciprocal_bounded
end ES242
