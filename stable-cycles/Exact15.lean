import Stable15
import Lower15

namespace Exact15
open Lower15

/-- The explicit graph from Stable15 meets exactly the same stability predicate
    as the general lower bound, with no restriction on competitors' order. -/
theorem exampleStable : Stable Stable15.edges 18 := by
  intro x hx
  obtain ⟨c,len,nd,avoid,legal,adj⟩ := Stable15.deletionCycle ⟨x,hx⟩
  exact ⟨c,⟨len,nd,legal,adj⟩,avoid⟩

/-- A simple graph is encoded by a list of distinct, canonically ordered
    vertex pairs with both endpoints in {0,...,n-1}. -/
def Simple (E : Edges) (n : Nat) : Prop :=
  E.Nodup ∧ ∀ ab ∈ E, ab.1 < ab.2 ∧ ab.2 < n

/-- An upper witness and the universal minimum bound, jointly checked. -/
theorem exact_minimum :
    (∃ n : Nat, ∃ E : Edges, 0 < n ∧ Simple E n ∧ Stable E n ∧ E.length = 23) ∧
    (∀ n : Nat, ∀ E : Edges, 0 < n → Simple E n → Stable E n → 23 ≤ E.length) := by
  constructor
  · obtain ⟨len,nd,bounds⟩ := Stable15.edgeCount
    refine ⟨18, Stable15.edges, by decide, ⟨nd,?_⟩, exampleStable, len⟩
    rintro ⟨u,v⟩ he
    exact of_decide_eq_true (List.all_eq_true.mp bounds (u,v) he)
  · exact fun _ _ hn _ hs => lower hn hs

#print axioms exampleStable
#print axioms exact_minimum
end Exact15
