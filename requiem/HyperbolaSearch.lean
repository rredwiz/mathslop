import TypeIIDescent
namespace TypeIIDescent

/-- A direct fixed-shift factorization. -/
def DirectShift (p q : Nat) : Prop :=
  ∃ a v h : Nat, 0 < a ∧ 0 < v ∧ 0 < h ∧ 0 < q ∧ p+q=4*(a*h*v) ∧ q ∣ a+v

theorem directWitness {p q : Nat} (w : DirectShift p q) : ∃ R, Witness p R := by
  obtain ⟨a,v,h,ap,vp,hp,qp,eq,t,ht⟩ := w
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at ht; omega)
  let R := 4*a*t*h - 1
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) ap) tp) hp
  have old : R+1=4*a*t*h := by unfold R; omega
  have aux : (p+q)*t=(R+1)*v := by rw [eq,old]; ac_rfl
  rw [Nat.add_mul,Nat.add_mul R,Nat.one_mul,←ht] at aux
  exact ⟨R,a,t,h,old,v,by omega⟩

theorem hyperbolaLeast {p a t h R : Nat} (B : Nat) (old : R+1 = 4*a*t*h)
    (w : R ∣ p*t+a) (least : ∀ S, Witness p S → R ≤ S) :
    (∃ q, q < B ∧ DirectShift p q) ∨ B*R ≤ 2*p+B := by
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
  by_cases hit : 4*(a*h*v) < p+B
  · let q := 4*(a*h*v)-p
    have eq : p+q=4*(a*h*v) := by unfold q; omega
    rw [←eq,Nat.add_mul] at key
    exact .inl ⟨q,by omega,a,v,h,ha,vp,hh,by omega,eq,t,by omega⟩
  · have lb := Nat.mul_le_mul_right t (show p+B ≤ 4*(a*h*v) by omega)
    rw [Nat.add_mul] at lb
    have atv := Nat.mul_le_mul_left p (show B*t ≤ 2*v by omega)
    have b : B*R ≤ 2*p + B := by
      apply Nat.le_of_mul_le_mul_right _ vp
      calc
        _ = B*(R*v) := by ac_rfl
        _ = p*(B*t)+B*a := by rw [← hv,Nat.mul_add]; ac_rfl
        _ ≤ p*(2*v)+B*v := Nat.add_le_add atv (Nat.mul_le_mul_left _ av)
        _ = _ := by rw [Nat.add_mul]; ac_rfl
    exact .inr b

/-- The search may be split at any B, trading shift size against modulus
size. Choosing B close to √(2p) makes both comparable. The auxiliary
factorization cost is not bounded by this theorem. -/
theorem hyperbolaSearch (p B : Nat) :
    (∃ R, Witness p R) ↔
    (∃ q, q < B ∧ DirectShift p q) ∨ (∃ R, Witness p R ∧ B*R ≤ 2*p+B) := by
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
        rcases hyperbolaLeast B old cond least with hit | small
        · exact .inl hit
        · exact .inr ⟨R,⟨a,t,h,old,cond⟩,small⟩
  · rintro (⟨q,_,hit⟩ | ⟨R,w,_⟩)
    · exact directWitness hit
    · exact ⟨R,w⟩

/-- Both outer scans can be kept at square-root scale. -/
theorem balancedSearch {p B : Nat} (bp : 0 < B) (big : 2*p ≤ B*B) :
    (∃ R, Witness p R) ↔
    (∃ q, q < B ∧ DirectShift p q) ∨ (∃ R, Witness p R ∧ R ≤ B+1) := by
  constructor
  · intro h
    rcases (hyperbolaSearch p B).mp h with shift | ⟨R,w,small⟩
    · exact .inl shift
    · refine .inr ⟨R,w,Nat.le_of_mul_le_mul_left ?_ bp⟩
      rw [Nat.mul_add,Nat.mul_one]
      omega
  · rintro (⟨q,_,hit⟩ | ⟨R,w,_⟩)
    · exact directWitness hit
    · exact ⟨R,w⟩

#print axioms balancedSearch
#print axioms directWitness
#print axioms hyperbolaLeast
#print axioms hyperbolaSearch
end TypeIIDescent
