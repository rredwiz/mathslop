import Transitions
namespace TenProjection
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def charge (K h f : Nat) (xs ys : Jobs) : Prop :=
  if gap xs = 0 then h+1+K*(xs.length+ys.length) ≤ f
  else h+1+K*(xs.length+ys.length)+xs.length ≤ f+K

theorem charge_of {K h f : Nat} {xs ys : Jobs}
    (small : xs.length+ys.length ≤ K) (good : h+1+K*(xs.length+ys.length) ≤ f) :
    charge K h f xs ys := by
  unfold charge; split <;> omega

theorem needsFuel {K h f : Nat} {xs ys : Jobs} (ok : charge K h f xs ys) :
    0 < f := by
  cases xs with
  | nil => rw [charge,gap,if_pos rfl] at ok; omega
  | cons j xs =>
    rw [charge,List.length_cons,Nat.succ_add xs.length ys.length,Nat.mul_succ K (xs.length+ys.length)] at ok
    split at ok <;> omega

theorem poly_step (xs ys : Jobs) (j : Job) :
    polynomial (lengths ys ++ lengths (j::xs)) =
      factor j.size * polynomial (lengths ys ++ lengths xs) := by
  change polynomial (lengths ys ++ (j.size::lengths xs)) = _
  rw [poly_append,poly_cons,poly_append,← Nat.mul_assoc, Nat.mul_comm _ (factor j.size),
      Nat.mul_assoc]

theorem poly_swap (xs ys : Jobs) (j : Job) :
    polynomial (lengths ys ++ lengths (j::xs)) =
      polynomial (lengths (j::ys) ++ lengths xs) := by
  rw [poly_step]
  change _ = polynomial ((j.size::lengths ys) ++ lengths xs)
  rw [List.cons_append,poly_cons]

theorem orRight {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl
theorem orLeft {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem solve_ok {f K w h due : Nat} {xs ys : Jobs}
    (st : State w h due xs ys) (lim : K ≤ 12)
    (small : xs.length+ys.length ≤ K) (enough : charge K h f xs ys) :
    solve f h due (polynomial (lengths ys ++ lengths xs))
      (polynomial (lengths xs)) (lengths xs) (lengths ys) = true := by
  induction f generalizing h due xs ys with
  | zero => exact False.elim ((Nat.not_lt_zero _) (needsFuel enough))
  | succ f ih =>
    cases h with
    | zero =>
      have emptyX := noJobs st.fitX
      have emptyY := noJobs st.fitY
      subst xs ys
      rw [solve]
      rfl
    | succ h =>
      rw [solve]
      simp only [beq_iff_eq,Nat.succ_ne_zero,if_false,st.current]
      by_cases hg : gap xs = 0
      · rw [if_pos hg]
        have ok := st.advance hg
        have sm : ((ys++xs).map step).length+([]:Jobs).length ≤ K := by
          rw [List.length_map,List.length_append,List.length_nil]
          omega
        have good : charge K h f ((ys++xs).map step) [] := by
          apply charge_of sm
          rw [charge,if_pos hg] at enough
          simp only [List.length_map,List.length_append,List.length_nil,Nat.add_zero,Nat.add_comm ys.length xs.length]
          omega
        have z := ih ok sm good
        rw [length_step,len_append] at z
        exact z
      · rw [if_neg hg, if_neg (no_bad_prune xs (by omega))]
        cases xs with
        | nil => exact False.elim (hg rfl)
        | cons j xs =>
          rw [charge,if_neg hg,List.length_cons,Nat.succ_add xs.length ys.length,Nat.mul_succ K (xs.length+ys.length)] at enough
          rw [List.length_cons] at small
          have divQ : polynomial (lengths (j::xs)) / factor j.size = polynomial (lengths xs) := by
            change polynomial (j.size::lengths xs) / _ = _
            rw [poly_cons,Nat.mul_div_cancel_left _ (factor_pos _)]
          by_cases start : j.start = 0
          · have ok := st.take start
            have sm : xs.length+ys.length ≤ K := by omega
            have good : charge K (h+1) f xs ys := by apply charge_of sm; omega
            have z := ih ok sm good
            have can : j.size ≤ gap (j::xs) := by
              rw [gap,if_pos start]; omega
            have hs : j.size ≤ h+1 := by
              have l := st.fitX j (.head _); omega
            have divP : polynomial (lengths ys ++ lengths (j::xs)) / factor j.size =
                polynomial (lengths ys ++ lengths xs) := by
              rw [poly_step,Nat.mul_div_cancel_left _ (factor_pos _)]
            rw [← divP, ← divQ] at z
            apply orRight
            simp only [decide_eq_true can, decide_eq_true hs, Bool.true_and]
            exact z
          · have ok := st.skip (Nat.pos_of_ne_zero start)
            have sm : xs.length + (j::ys).length ≤ K := by rw [List.length_cons];omega
            have good : charge K (h+1) f xs (j::ys) := by
              rw [gap,if_neg start] at hg
              rw [charge,if_neg hg,List.length_cons,Nat.add_succ xs.length ys.length,Nat.mul_succ K (xs.length+ys.length)]
              omega
            have z := ih ok sm good
            rw [← poly_swap,← divQ] at z
            apply orLeft
            exact z

theorem sweep_ok {w h : Nat} {xs : Jobs} (small : w<128)
    (fit : Fits h xs) (len : xs.length ≤ 12) (rows : ∀ t, t < h → occ xs t = w) :
    sweep (lengths xs) w h = true := by
  have base := initial small fit rows
  have N : xs.length+([]:Jobs).length ≤ xs.length := Nat.le_refl _
  have fuel : charge xs.length h (h+(lengths xs).length*(lengths xs).length+1) xs [] := by
    apply charge_of N
    simp only [lengths,List.length_map,List.length_nil,Nat.add_zero]
    omega
  exact solve_ok base len N fuel

#print axioms sweep_ok
end TenProjection

