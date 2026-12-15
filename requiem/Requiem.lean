import Reduction
import FactorPair

namespace ES242

def BoundedFactors (n : Nat) : Prop :=
  ∃ x : Nat, n < 4*x ∧ 4*x ≤ 3*n ∧
    ∃ u v : Int, 0 < u ∧ 0 < v ∧ u*v = (↑n*↑x)*(↑n*↑x) ∧
      (4*(x : Int)-(n : Int)) ∣ u+↑n*↑x ∧ (4*(x : Int)-(n : Int)) ∣ v+↑n*↑x

/-- This is the exact remaining goal, not a proof of either side. -/
theorem full_iff_hardPrimeFactors :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → Hard840 p → BoundedFactors p := by
  rw [iffPrime840]
  constructor
  · intro h p prime hard
    exact (erdosStraus_iff_boundedFactors (n := p) (by have := prime.1; omega)).mp
      (h p prime hard)
  · intro h p prime hard
    exact (erdosStraus_iff_boundedFactors (n := p) (by have := prime.1; omega)).mpr
      (h p prime hard)

#print axioms full_iff_hardPrimeFactors
end ES242
