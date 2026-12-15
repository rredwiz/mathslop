import Std
namespace Stable15
/-- Simple undirected graph on vertices 0,...,17. -/
def edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 10), (10, 11), (3, 11), (1, 4), (1, 12), (12, 13), (5, 13), (2, 4), (2, 6), (3, 5), (3, 7), (4, 8), (5, 9), (6, 7), (6, 14), (14, 15), (9, 15), (7, 16), (16, 17), (8, 17), (8, 9)]
def cycles : List (List Nat) := [
  [1, 4, 2, 6, 14, 15, 9, 8, 17, 16, 7, 3, 5, 13, 12],
  [0, 2, 4, 8, 17, 16, 7, 6, 14, 15, 9, 5, 3, 11, 10],
  [0, 1, 4, 8, 17, 16, 7, 6, 14, 15, 9, 5, 3, 11, 10],
  [0, 1, 12, 13, 5, 9, 15, 14, 6, 7, 16, 17, 8, 4, 2],
  [0, 1, 12, 13, 5, 3, 7, 16, 17, 8, 9, 15, 14, 6, 2],
  [0, 1, 4, 2, 6, 14, 15, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 2, 6, 14, 15, 9, 8, 4, 1, 12, 13, 5, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 15, 14, 6, 7, 3, 11, 10],
  [0, 2, 6, 7, 16, 17, 8, 4, 1, 12, 13, 5, 3, 11, 10],
  [0, 1, 12, 13, 5, 3, 7, 16, 17, 8, 9, 15, 14, 6, 2],
  [0, 1, 12, 13, 5, 3, 7, 16, 17, 8, 9, 15, 14, 6, 2],
  [0, 1, 4, 2, 6, 14, 15, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 1, 4, 2, 6, 14, 15, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 8, 17, 16, 7, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 15, 14, 6, 7, 3, 11, 10],
  [0, 2, 4, 1, 12, 13, 5, 9, 15, 14, 6, 7, 3, 11, 10]
]
def adj (a b : Nat) : Prop := (a,b) ∈ edges ∨ (b,a) ∈ edges
def steps (c : List Nat) : List (Nat × Nat) := c.zip (c.drop 1 ++ c.take 1)
def cycleAt (v : Fin 18) : List Nat := cycles[v.val]!
def good (v : Fin 18) : Prop :=
  (cycleAt v).length = 15 ∧ (cycleAt v).Nodup ∧ v.val ∉ cycleAt v ∧
  ((cycleAt v).all fun w => decide (w < 18)) = true ∧
  ((steps (cycleAt v)).all fun (a,b) => edges.contains (a,b) || edges.contains (b,a)) = true
instance (v : Fin 18) : Decidable (good v) := by unfold good; infer_instance

theorem edgeCount : edges.length = 23 ∧ edges.Nodup ∧
    (edges.all fun (a,b) => decide (a < b ∧ b < 18)) = true := by
  unfold edges
  decide +kernel

theorem cycleCertificates : ∀ v : Fin 18, good v := by
  decide +kernel

/-- Certificate exposed without a bespoke Boolean predicate:
    the listed vertices are distinct, legal, not deleted, and every
    consecutive pair (including last-to-first) is an edge. -/
theorem deletionCycle (v : Fin 18) :
    ∃ c : List Nat, c.length = 15 ∧ c.Nodup ∧ v.val ∉ c ∧
      (∀ w ∈ c, w < 18) ∧ (∀ ab ∈ steps c, adj ab.1 ab.2) := by
  have ⟨h1,h2,h3,h4,h5⟩ := cycleCertificates v
  refine ⟨cycleAt v,h1,h2,h3,?_,?_⟩
  · intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp h4 w hw)
  · rintro ⟨a,b⟩ hab
    have h := List.all_eq_true.mp h5 (a,b) hab
    rw [Bool.or_eq_true] at h
    exact h.imp List.contains_iff_mem.mp List.contains_iff_mem.mp

#print axioms edgeCount
#print axioms deletionCycle
end Stable15
