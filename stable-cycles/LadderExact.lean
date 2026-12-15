import LadderLower
import Bridge

/-!
The explicit infinite construction and the universal lower bound use exactly
the same finite graph encoding. No published bound is a hypothesis.
-/

namespace Ladder

/-- Integer form of e ≥ k + ceil(2*sqrt(k-1)). The subtraction is in Nat:
    when k ≥ 3 this inequality itself implies e > k. -/
theorem general_lower {k : Nat} {E : Graph} (hk : 3 ≤ k) (hs : Stable E k) :
    4*(k-1) ≤ (E.length-k)*(E.length-k) := by
  by_cases small : E.length < 2*k
  · obtain ⟨N,B,lo,h₁,h₂⟩ := LadderLower.counting hk hs small
    exact numeric k E.length N B hk lo h₁ h₂
  · exact large k E.length hk (by omega)

/-- Finite-support version. Isolated vertices cannot be needed to witness
    a cycle; the graph must have nonempty support to avoid vacuity. -/
def StableOnSupport (E : Graph) (k : Nat) : Prop :=
  support E ≠ [] ∧ ∀ x ∈ support E, ∃ c : List V,
    c.length = k ∧ c.Nodup ∧ x ∉ c ∧
    (∀ y ∈ c, y ∈ support E) ∧ (∀ e ∈ steps c, Adj E e.1 e.2)

theorem from_support {E : Graph} {k : Nat} (hs : StableOnSupport E k) :
    Stable E k := by
  intro x
  by_cases hx : x ∈ support E
  · obtain ⟨c,len,nd,avoid,_,edges⟩ := hs.2 x hx
    exact ⟨c,len,nd,avoid,edges⟩
  · obtain ⟨y,t,eq⟩ := List.exists_cons_of_ne_nil hs.1
    obtain ⟨c,len,nd,_,incl,edges⟩ := hs.2 y (by simp [eq])
    exact ⟨c,len,nd,fun h => hx (incl x h),edges⟩

theorem support_equiv {E : Graph} {k : Nat} (hk : 3 ≤ k) :
    StableOnSupport E k ↔ Stable E k := by
  refine ⟨from_support,?_⟩
  intro hs
  constructor
  · obtain ⟨c,len,_,_,edges⟩ := hs (0,0)
    have ne : c ≠ [] := by intro eq; simp [eq] at len; omega
    obtain ⟨x,t,eq⟩ := List.exists_cons_of_ne_nil ne
    have mem := cycle_in_support E c edges x (by simp [eq])
    intro bad; simp [bad] at mem
  · intro x _
    obtain ⟨c,len,nd,avoid,edges⟩ := hs x
    exact ⟨c,len,nd,avoid,cycle_in_support E c edges,edges⟩

theorem optimal {a b : Nat} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ b+2) (hba : b ≤ a+2) {E : Graph} (hs : Stable E (a*b+3)) :
    (a*b+3)+a+b+1 ≤ E.length := by
  have result := general_lower (by omega) hs
  exact matching_numeric_lower a b E.length ha hb hab hba result

/-- A construction attaining the universal minimum, on a finite simple graph,
    for every a ≥ 3 and b ≥ 2 with |a-b| ≤ 2. -/
theorem exact_minimum (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ b+2) (hba : b ≤ a+2) :
    (∃ E : Graph, Simple E ∧ E.length = (a*b+3)+a+b+1 ∧ Stable E (a*b+3)) ∧
    (∀ E : Graph, Simple E → Stable E (a*b+3) → (a*b+3)+a+b+1 ≤ E.length) :=
  ⟨universal a b ha hb, fun _ _ hs => optimal ha hb hab hba hs⟩

/-- Same result with quantifiers over finite support only. -/
theorem exact_on_support (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ b+2) (hba : b ≤ a+2) :
    (∃ E : Graph, Simple E ∧ E.length = (a*b+3)+a+b+1 ∧ StableOnSupport E (a*b+3)) ∧
    (∀ E : Graph, Simple E → StableOnSupport E (a*b+3) → (a*b+3)+a+b+1 ≤ E.length) := by
  obtain ⟨⟨E,s,len,stable⟩,best⟩ := exact_minimum a b ha hb hab hba
  exact ⟨⟨E,s,len,(support_equiv (by omega)).mpr stable⟩,fun g h t => best g h (from_support t)⟩

theorem fifteen :
    (∃ E : Graph, Simple E ∧ E.length = 23 ∧ StableOnSupport E 15) ∧
    (∀ E : Graph, Simple E → StableOnSupport E 15 → 23 ≤ E.length) :=
  exact_on_support 3 4 (by decide) (by decide) (by decide) (by decide)

#print axioms general_lower
#print axioms exact_minimum
#print axioms exact_on_support
#print axioms fifteen

end Ladder
