import Std

/-! The ordinary Erdős–Straus conjecture allows repeated denominators.
    We state it with positive naturals and cross-multiply, avoiding truncated
    natural division. The conjecture is only DEFINED here, not assumed or proved. -/
namespace ES242

def Witness (n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

def Holds (n : Nat) : Prop := ∃ x y z : Nat, Witness n x y z

def FullConjecture : Prop := ∀ n : Nat, 2 ≤ n → Holds n

theorem scale {n k : Nat} (hk : 0 < k) (h : Holds n) : Holds (k * n) := by
  rcases h with ⟨x, y, z, hx, hy, hz, he⟩
  refine ⟨k*x, k*y, k*z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  have l : 4*(k*x)*(k*y)*(k*z) = (k*k*k)*(4*x*y*z) := by
    ac_rfl
  have r : (k*n)*((k*x)*(k*y)+(k*x)*(k*z)+(k*y)*(k*z)) =
      (k*k*k)*(n*(x*y+x*z+y*z)) := by
    simp only [Nat.mul_add]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  exact l.trans ((congrArg ((k*k*k) * ·) he).trans r.symm)

theorem evenInput (k : Nat) (hk : 0 < k) : Holds (2*k) := by
  rw [Nat.mul_comm 2 k]
  apply scale hk
  exact ⟨2, 2, 1, by decide, by decide, by decide, by decide⟩

theorem modThreeTwo (k : Nat) : Holds (3*k+2) := by
  let n := 3*k+2
  let t := k+1
  have hn : 0 < n := by omega
  have ht : 0 < t := by omega
  refine ⟨t,n,n*t,ht,hn,Nat.mul_pos hn ht,?_⟩
  have h : 4*t = t+n+1 := by omega
  calc
    4*t*n*(n*t) = (4*t)*(n*n*t) := by ac_rfl
    _ = (t+n+1)*(n*n*t) := by rw [h]
    _ = n*(t*n+t*(n*t)+n*(n*t)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      ac_rfl

theorem mod24Thirteen (k : Nat) : Holds (24*k+13) := by
  let n := 24*k+13
  let t := 3*k+2
  let x := 2*t
  have hn : 0 < n := by omega
  have ht : 0 < t := by omega
  have hx : 0 < x := Nat.mul_pos (by decide) ht
  refine ⟨x,n*t,n*x,hx,Nat.mul_pos hn ht,Nat.mul_pos hn hx,?_⟩
  have h : 4*x = n+3 := by omega
  have h1 : 3*t = x+t := by omega
  calc
    4*x*(n*t)*(n*x) = (4*x)*(n*n*t*x) := by ac_rfl
    _ = (n+3)*(n*n*t*x) := by rw [h]
    _ = n*(x*(n*t)+x*(n*x)+(n*t)*(n*x)) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hh : 3*(n*n*t*x) = n*n*x*x + n*n*x*t := by
        calc
          _ = (3*t)*(n*n*x) := by ac_rfl
          _ = (x+t)*(n*n*x) := by rw [h1]
          _ = _ := by simp only [Nat.add_mul]; ac_rfl
      rw [hh]
      ac_rfl

theorem multipleOfThree (k : Nat) (hk : 0 < k) : Holds (3*k) := by
  rw [Nat.mul_comm 3 k]
  apply scale hk
  exact ⟨1, 6, 6, by decide, by decide, by decide, by decide⟩

theorem modFourThree (k : Nat) : Holds (4*k+3) := by
  let n := 4*k+3
  let t := k+1
  have hn : 0 < n := by omega
  have ht : 0 < t := by omega
  let u := 2*n*t
  have hu : 0 < u := Nat.mul_pos (Nat.mul_pos (by decide) hn) ht
  refine ⟨t,u,u,ht,hu,hu,?_⟩
  have h : 4*t = n+1 := by omega
  calc
    4*t*u*u = (n+1)*u*u := by rw [h]
    _ = n*(t*u+t*u+u*u) := by
      have fac : u*u = n*(t*u+t*u) := by
        calc
          u*u = 2*(n*(t*u)) := by dsimp [u]; ac_rfl
          _ = _ := by rw [Nat.two_mul, Nat.mul_add]
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      rw [show n*u*u = n*(u*u) by ac_rfl, ← Nat.mul_add n (t*u) (t*u), ← fac]
      exact Nat.add_comm _ _

theorem outsideResidueOne (n : Nat) (hn : 2 ≤ n) (h : n%24 ≠ 1) : Holds n := by
  by_cases h2 : n%2 = 0
  · have he : n = 2*(n/2) := by omega
    rw [he]
    exact evenInput (n/2) (by omega)
  by_cases h3 : n%3 = 0
  · have he : n = 3*(n/3) := by omega
    rw [he]
    exact multipleOfThree (n/3) (by omega)
  by_cases h3' : n%3 = 2
  · have he : n = 3*(n/3)+2 := by omega
    rw [he]
    exact modThreeTwo (n/3)
  by_cases h4 : n%4 = 3
  · have he : n = 4*(n/4)+3 := by omega
    rw [he]
    exact modFourThree (n/4)
  have he : n = 24*(n/24)+13 := by omega
  rw [he]
  exact mod24Thirteen (n/24)

theorem iffResidueOne : FullConjecture ↔ (∀ n : Nat, 2 ≤ n → n%24 = 1 → Holds n) := by
  constructor
  · intro hf n hn _
    exact hf n hn
  · intro hr n hn
    by_cases h : n%24 = 1
    · exact hr n hn h
    · exact outsideResidueOne n hn h

theorem example28 : Witness 119945383009 29986345780 33156219154073968760
    1426197253135369860280 := by
  unfold Witness
  decide

#print axioms scale
#print axioms evenInput
#print axioms modThreeTwo
#print axioms mod24Thirteen
#print axioms outsideResidueOne
#print axioms iffResidueOne
#print axioms example28
end ES242
