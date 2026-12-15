import Nine
import Reduction9240

/-! Exact classification in ES242's own Witness predicate; the two predicates
    are definitionally identical. This is a single-prime result only. -/
namespace ES242.Example
open ESCertificate ESCertificate.Nine

theorem sameWitness : Witness = ESCertificate.Solution := rfl

theorem hardPrime : Reduction9240.IsPrime target ∧ Reduction9240.Hard9240 target ∧
    Holds target := ⟨targetPrime, by decide +kernel, _, _, _, witness⟩

private theorem swapXY {x y z : Nat} (h : Witness target x y z) :
    Witness target y x z := by
  refine ⟨h.2.1, h.1, h.2.2.1, ?_⟩
  calc
    _ = 4*x*y*z := by ac_rfl
    _ = _ := h.2.2.2
    _ = _ := by ac_rfl

private theorem swapYZ {x y z : Nat} (h : Witness target x y z) :
    Witness target x z y := by
  refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
  calc
    _ = 4*x*y*z := by ac_rfl
    _ = _ := h.2.2.2
    _ = _ := by ac_rfl

private theorem swapXZ {x y z : Nat} (h : Witness target x y z) :
    Witness target z y x := swapXY (swapYZ (swapXY h))

theorem minimum {x y z : Nat} (h : Witness target x y z) :
    first ≤ x ∧ first ≤ y ∧ first ≤ z :=
  ⟨exactMinimum.2 x y z h, exactMinimum.2 y x z (swapXY h), exactMinimum.2 z y x (swapXZ h)⟩

def ordered : List (Nat × Nat) := pairs ++ pairs.map Prod.swap

theorem ordered_iff (y z : Nat) : (y,z) ∈ ordered ↔ Witness target first y z := by
  rw [ordered, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨⟨u,v⟩, huv, e⟩)
    · exact ((exactlyNine.2.2 y z).mp h).2
    · change (v,u) = (y,z) at e
      cases e
      exact swapYZ ((exactlyNine.2.2 _ _).mp huv).2
  · intro h
    rcases Nat.le_total y z with hyz | hzy
    · exact .inl ((exactlyNine.2.2 y z).mpr ⟨hyz,h⟩)
    · exact .inr ⟨(z,y), (exactlyNine.2.2 z y).mpr ⟨hzy,swapYZ h⟩,rfl⟩

def triples : List (Nat × Nat × Nat) :=
  ordered.map (fun p => (first,p.1,p.2)) ++
  ordered.map (fun p => (p.1,first,p.2)) ++
  ordered.map (fun p => (p.2,p.1,first))

set_option maxRecDepth 2048

theorem exactly54 :
    triples.length = 54 ∧ triples.Nodup ∧
    (∀ x y z, (x,y,z) ∈ triples ↔
      Witness target x y z ∧ min x (min y z) = first) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro x y z
  simp only [triples, List.mem_append, List.mem_map]
  constructor
  · rintro ((⟨⟨u,v⟩, h, e⟩ | ⟨⟨u,v⟩, h, e⟩) | ⟨⟨u,v⟩, h, e⟩)
    · change (first,u,v) = (x,y,z) at e
      cases e
      have hw := (ordered_iff _ _).mp h
      have hm := minimum hw
      exact ⟨hw, by omega⟩
    · change (u,first,v) = (x,y,z) at e
      cases e
      have hw := swapXY ((ordered_iff _ _).mp h)
      have hm := minimum hw
      exact ⟨hw, by omega⟩
    · change (v,u,first) = (x,y,z) at e
      cases e
      have hw := swapXZ ((ordered_iff _ _).mp h)
      have hm := minimum hw
      exact ⟨hw, by omega⟩
  · rintro ⟨hw,hmin⟩
    have he : x = first ∨ y = first ∨ z = first := by omega
    rcases he with rfl' | rfl' | rfl'
    · subst x
      exact .inl (.inl ⟨(y,z),(ordered_iff y z).mpr hw,rfl⟩)
    · subst y
      exact .inl (.inr ⟨(x,z),(ordered_iff x z).mpr (swapXY hw),rfl⟩)
    · subst z
      exact .inr ⟨(y,x),(ordered_iff y x).mpr (swapXZ hw),rfl⟩

/-- Even after restricting the problem to the 34 hard residue classes,
    testing fewer than 28 consecutive first denominators is not universal. -/
theorem capLowerBound (k : Nat)
    (h : ∀ p : Nat, Reduction9240.IsPrime p → Reduction9240.Hard9240 p →
      ∃ x y z : Nat, Witness p x y z ∧ x < (p+3)/4 + k) : 28 ≤ k := by
  obtain ⟨x,y,z,hw,hx⟩ := h target hardPrime.1 hardPrime.2.1
  have hmin := exactMinimum.2 x y z hw
  omega

#print axioms capLowerBound
#print axioms hardPrime
#print axioms exactly54
end ES242.Example
