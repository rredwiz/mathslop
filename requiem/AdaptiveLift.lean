import Std

namespace AdaptiveLift
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
private theorem small :
    ∀ (v c d : Fin 6) (u : Fin 11),
      0 < u.val → 0 < v.val → 0 < c.val → 0 < d.val →
      4 * (c.val * v.val * d.val) * u.val = 11*u.val + v.val + c.val →
      (4 * u.val * v.val * d.val) % 11 ≠ 10 ∧
      (4 * u.val * v.val * d.val) % 11 ≠ 6 := by decide +kernel

theorem blocked {u v d c : Nat}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hc : 0 < c)
    (h : 4 * (c*v*d) * u = 11*u + v + c) :
    (4*u*v*d)%11 ≠ 10 ∧ (4*u*v*d)%11 ≠ 6 := by
  have v1 : v ≤ c*v*d := Nat.le_trans (Nat.le_mul_of_pos_left v hc)
    (Nat.le_mul_of_pos_right _ hd)
  have c1 : c ≤ c*v*d := Nat.le_trans (Nat.le_mul_of_pos_right c hv)
    (Nat.le_mul_of_pos_right _ hd)
  have d1 : d ≤ c*v*d := Nat.le_mul_of_pos_left d (Nat.mul_pos hc hv)
  have gt : 11 < 4*(c*v*d) := by
    apply Nat.lt_of_not_ge
    intro hle
    have := Nat.mul_le_mul_right u hle
    omega
  have gu := Nat.mul_le_mul_right u gt
  rw [Nat.succ_mul] at gu
  have t : (4*(c*v*d)-11)*u = v+c := by
    rw [Nat.sub_mul, h]
    omega
  have w := Nat.le_mul_of_pos_right (4*(c*v*d)-11) hu
  rw [t] at w
  exact small ⟨v, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ ⟨u, by omega⟩ hu hv hc hd h

/-- The ratio 11u/v cannot yield the signed-product certificate at
    x=(p+4uvd-1)/4 when 11 divides x in these two classes. -/
theorem no_lift {p x u v d c : Nat}
    (hp : p%11 = 2 ∨ p%11 = 6)
    (hx : 4*x+1 = p+4*u*v*d) (hr : 11 ∣ x)
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hc : 0 < c)
    (h : 4*u*v*d*c = 11*u + v + c) : False := by
  obtain ⟨k, hk⟩ := hr
  have ha : 4*(c*v*d)*u = 11*u + v + c := by
    rw [← h]
    ac_rfl
  have hbad := blocked hu hv hd hc ha
  omega
#print axioms blocked
#print axioms no_lift
end AdaptiveLift

