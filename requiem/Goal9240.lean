import Requiem
import Reduction9240

/-!
# Exact factor-pair target for Erdős–Straus after sieving modulo 9240

The reduction is an equivalence, not a proof of the universal right-hand side.
The finite exception table is not a finite list of primes. This file formalizes
the residue restriction, not the additional C₃, C₈, C₄₀ denominator bounds.
-/

namespace ES242

/-- The entries as printed, in order, in Ionascu–Wilson (2011),
    Theorem 4, p. 26. See https://www.csm.ro/reviste/Revue_Mathematique/pdfs/2011/1/Ionascu.pdf#page=6 -/
def table9240 : List Nat :=
  [1^2, 13^2, 17^2, 19^2, 23^2, 29^2,
   31^2, 37^2, 41^2, 43^2, 13*157, 47^2,
   2521, 19*139, 2689, 53^2, 3361, 59^2,
   3529, 61^2, 29*149, 67^2, 71^2, 13*397,
   73^2, 5569, 31*199, 79^2, 83^2, 7561,
   7681, 89^2, 8089, 8761]

set_option maxRecDepth 4096 in
theorem table9240_correct : Reduction9240.residueList = table9240 := by
  decide

/-- Primality in each reduction is definitionally the same. -/
theorem samePrime9240 (p : Nat) : Reduction9240.IsPrime p ↔ IsPrime p := Iff.rfl

/-- The remaining obligation consists of all primes in these 34 progressions.
    This checks the two-way composition with the original target. -/
theorem full_iff_hardPrimeFactors9240 :
    FullConjecture ↔ ∀ p : Nat, IsPrime p → p % 9240 ∈ table9240 → BoundedFactors p := by
  rw [Reduction9240.main, table9240_correct]
  constructor
  · intro h p prime hard
    exact (erdosStraus_iff_boundedFactors (n := p) (by have := prime.1; omega)).mp
      (h p prime hard)
  · intro h p prime hard
    exact (erdosStraus_iff_boundedFactors (n := p) (by have := prime.1; omega)).mpr
      (h p prime hard)

#print axioms table9240_correct
#print axioms samePrime9240
#print axioms full_iff_hardPrimeFactors9240

end ES242

