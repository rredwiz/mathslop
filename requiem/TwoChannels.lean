import Reduction

namespace ES242

/-- If N = s*t*b and t+b=q*k, then q/N is the sum of 1/(s*t*k) and 1/(s*b*k)
    whenever the denominators are positive. This is the cross-multiplied identity. -/
theorem ratioSplit (s t b q k : Nat) (h : t+b=q*k) :
    q*(s*t*k)*(s*b*k) = (s*t*b)*(s*t*k+s*b*k) := by
  calc
    _ = (s*t*b)*(s*k*(q*k)) := by ac_rfl
    _ = _ := by rw [← h]; simp only [Nat.mul_add]; ac_rfl

/-- The direct fixed-denominator channel. -/
theorem channelDirect {p x q s t b k : Nat}
    (hx : 0 < x) (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hk : 0 < k)
    (hxEq : 4*x=p+q) (hN : p*x=s*t*b) (h : t+b=q*k) : Holds p := by
  apply splitResidual hx (Nat.mul_pos (Nat.mul_pos hs ht) hk)
    (Nat.mul_pos (Nat.mul_pos hs hb) hk) hxEq
  rw [hN]
  exact ratioSplit s t b q k h

/-- The reciprocal Type I channel: use the witness at N=(qp+1)/4 and append p*N.
    This is sufficient; it does not assert that such a factor pair always exists. -/
theorem channelReciprocal {p q s t b k : Nat}
    (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hk : 0 < k)
    (hN : 4*(s*t*b)=q*p+1) (h : t+b=q*k) : Holds p := by
  let N := s*t*b
  let x := p*N
  have hx : 0 < x := Nat.mul_pos hp (Nat.mul_pos (Nat.mul_pos hs ht) hb)
  have hshift : 4*x=p+q*p*p := by
    calc
      4*x = p*(4*N) := by dsimp [x]; ac_rfl
      _ = p*(q*p+1) := by rw [show 4*N=q*p+1 from hN]
      _ = _ := by simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  apply splitResidual hx (Nat.mul_pos (Nat.mul_pos hs ht) hk)
    (Nat.mul_pos (Nat.mul_pos hs hb) hk) hshift
  calc
    _ = (p*p)*(q*(s*t*k)*(s*b*k)) := by ac_rfl
    _ = _ := by rw [ratioSplit s t b q k h]; dsimp [x,N]; ac_rfl

#print axioms ratioSplit
#print axioms channelDirect
#print axioms channelReciprocal
end ES242
