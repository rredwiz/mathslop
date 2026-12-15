import Std
namespace Ladder

theorem branch_product {k e N B : Nat} (hk : 3 ≤ k) (hN : k ≤ N)
    (hE : 2*N+B ≤ 2*e) (hB : 2*N+(k-1)*B ≤ N*B) :
    ∃ t : Nat, (k-1)+t ≤ e ∧ k-1 ≤ (e-k-t)*t := by
  let t := N-(k-1)
  have Nt : N = (k-1)+t := by unfold t; omega
  have lower : 2*N ≤ t*B := by
    have eq : N*B = (k-1)*B + t*B := by rw [← Nat.add_mul,← Nt]
    omega
  have prod := Nat.mul_le_mul_left t (show B ≤ 2*(e-N) by omega)
  rw [←Nat.mul_assoc, Nat.mul_comm t 2,Nat.mul_assoc] at prod
  have bound : N ≤ t*(e-N) := by omega
  have s : 1 ≤ e-N := by
    by_cases h : e-N = 0
    · rw [h,Nat.mul_zero] at bound; omega
    · omega
  have de : e-N = (e-k-t)+1 := by omega
  rw [de,Nat.mul_add,Nat.mul_one,Nat.mul_comm t] at bound
  exact ⟨t,by omega,by omega⟩

theorem amgm_nat (r s : Nat) : 4*(r*s) ≤ (r+s)*(r+s) := by
  have easy (a b : Nat) (h : a ≤ b) : 4*(a*b) ≤ (a+b)*(a+b) := by
    obtain ⟨z,rfl⟩ := Nat.le.dest h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm z a]
    omega
  rcases Nat.le_total r s with h|h
  · exact easy _ _ h
  · rw [Nat.mul_comm r s,Nat.add_comm r s]; exact easy _ _ h

theorem product_lower {k e : Nat} (hk : 3 ≤ k)
    (h : ∃ t : Nat, (k-1)+t ≤ e ∧ k-1 ≤ (e-k-t)*t) :
    4*(k-1) ≤ (e-k)*(e-k) := by
  obtain ⟨t,_,ht⟩ := h
  have s : t ≤ e-k := by
    by_cases h : e-k-t=0
    · rw [h,Nat.zero_mul] at ht; omega
    · omega
  have u := amgm_nat (e-k-t) t
  rw [Nat.sub_add_cancel s] at u
  omega

theorem branch_lower {k e N B : Nat} (hk : 3 ≤ k) (hN : k ≤ N)
    (hE : 2*N+B ≤ 2*e) (hB : 2*N+(k-1)*B ≤ N*B) :
    4*(k-1) ≤ (e-k)*(e-k) :=
  product_lower hk (branch_product hk hN hE hB)

theorem large_lower {k e : Nat} (h : 2*k ≤ e) :
    4*(k-1) ≤ (e-k)*(e-k) := by
  have le := Nat.mul_le_mul (show k ≤ e-k by omega) (show k ≤ e-k by omega)
  by_cases q : k ≤ 1
  · rw [show k-1=0 by omega]; omega
  · let r := k-2
    have eq : k*k = (r+2)*(r+2) := by rw [show r+2=k by unfold r; omega]
    simp only [Nat.add_mul,Nat.mul_add] at eq
    unfold r at *
    omega

#print axioms branch_lower
#print axioms large_lower
end Ladder

namespace Ladder
theorem numeric (k e N B : Nat) (hk : 3 ≤ k) (lo : k ≤ N)
    (h₁ : 2*N+B ≤ 2*e) (h₂ : 2*N+k*B ≤ N*B+B) :
    4*(k-1) ≤ (e-k)*(e-k) := by
  have eq : k*B = (k-1)*B+B := by
    rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  exact branch_lower hk lo h₁ (by omega)

theorem large (k e : Nat) (_hk : 3 ≤ k) (he : 2*k ≤ e) :
    4*(k-1) ≤ (e-k)*(e-k) := large_lower he

#print axioms numeric
#print axioms large
end Ladder

