import SweepCore

namespace TenProjection
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/- A job is a square with relative start time and duration/width. -/
structure Job where
  start : Nat
  size : Nat
  deriving Repr, DecidableEq

abbrev Jobs := List Job
def lengths (xs : Jobs) := xs.map Job.size
def gap : Jobs → Nat
  | [] => 0
  | a::t => if a.start = 0 then a.size + gap t else gap t

def subs : List Nat → List Nat
  | [] => [0]
  | a::t => subs t ++ (subs t).map (fun x => a+x)

theorem mem_subs (xs : Jobs) : gap xs ∈ subs (lengths xs) := by
  induction xs with
  | nil => exact .head _
  | cons a l ih =>
    change gap (a::l) ∈ subs (a.size :: lengths l)
    rw [gap,subs,List.mem_append]
    split
    · exact Or.inr (List.mem_map_of_mem ih)
    · exact Or.inl ih

theorem card_subs (xs : List Nat) : (subs xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [subs,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def evalTerms : List Nat → Nat
  | [] => 0
  | a::t => 8192^a + evalTerms t

theorem eval_append (l r : List Nat) : evalTerms (l++r) = evalTerms l + evalTerms r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => rw [List.cons_append,evalTerms,ih,evalTerms,Nat.add_assoc]

theorem eval_shift (s : Nat) (l : List Nat) :
    evalTerms (l.map fun a => s+a) = 8192^s * evalTerms l := by
  induction l with
  | nil => exact (Nat.mul_zero _).symm
  | cons a l ih => rw [List.map_cons,evalTerms,ih,evalTerms,Nat.mul_add,Nat.pow_add]

theorem factor_eq (s : Nat) : factor s = 8192^s+1 := by
  rw [factor,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]

theorem factor_pos (s : Nat) : 0 < factor s := Nat.succ_pos _

theorem polyAux (l : List Nat) (k : Nat) :
    l.foldl (fun c s => c * factor s) k = k * evalTerms (subs l) := by
  induction l generalizing k with
  | nil => exact (Nat.mul_one _).symm
  | cons a l ih =>
    rw [List.foldl_cons,ih,Nat.mul_assoc,subs,eval_append,eval_shift,factor_eq,
      Nat.add_mul,Nat.one_mul,Nat.add_comm (evalTerms (subs l))]

theorem polynomial_eq (l : List Nat) : polynomial l = evalTerms (subs l) := by
  rw [polynomial,polyAux,Nat.one_mul]

theorem poly_append (l r : List Nat) : polynomial (l++r) = polynomial l * polynomial r := by
  unfold polynomial
  rw [List.foldl_append,polyAux r,polyAux r 1,Nat.one_mul]

theorem poly_cons (s : Nat) (l : List Nat) :
    polynomial (s::l) = factor s * polynomial l := by
  change polynomial ([s]++l) = _
  rw [poly_append]
  change 1 * factor s * polynomial l = _
  rw [Nat.one_mul]

theorem residue_bound (s d : Nat) :
    8192^s % (8192^d * 8192) ≤ 8192^d := by
  cases Nat.lt_or_ge d s with
  | inl h =>
    rw [← Nat.pow_succ,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 8192 h)]
    exact Nat.zero_le _
  | inr h => exact Nat.le_trans (Nat.mod_le _ _) (Nat.pow_le_pow_right (by decide) h)

theorem coeff_bounds (l : List Nat) (hl : l.length < 8192) (d : Nat) :
    evalTerms l % (8192^d * 8192) ≤ l.length * 8192^d ∧
    (d ∈ l → 8192^d ≤ evalTerms l % (8192^d * 8192)) := by
  induction l with
  | nil => simp [evalTerms]
  | cons a l ih =>
    rw [List.length_cons] at hl
    have t := ih (by omega)
    have k := Nat.add_le_add (residue_bound a d) t.1
    rw [Nat.add_comm (8192^d),← Nat.succ_mul, Nat.add_comm] at k
    have p := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by decide : 0<8192) (n:=d))
    rw [Nat.mul_comm 8192] at p
    rw [evalTerms,Nat.add_mod,Nat.add_comm,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k p)]
    refine ⟨k, ?_⟩
    intro hd
    cases List.mem_cons.mp hd with
    | inl h =>
      subst a
      have bound : 8192^d < 8192^d * 8192 := by
        have r := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 8192)
           (Nat.pow_pos (by decide : 0<8192) (n:=d))
        rw [Nat.mul_one] at r
        exact r
      rw [Nat.mod_eq_of_lt bound]
      exact Nat.le_add_left _ _
    | inr h => exact Nat.le_trans (t.2 h) (Nat.le_add_right _ _)

theorem no_bad_prune (xs : Jobs) (hx : xs.length ≤ 12) :
    ((polynomial (lengths xs) >>> (13*gap xs)) % 8192) ≠ 0 := by
  have hl : (subs (lengths xs)).length < 8192 := by
    rw [card_subs,lengths,List.length_map]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 2 > 0) hx) (by decide)
  have m := (coeff_bounds _ hl _).2 (mem_subs xs)
  rw [polynomial_eq,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  change evalTerms (subs (lengths xs)) / 8192^gap xs % 8192 ≠ 0
  rw [← Nat.mod_mul_right_div_self]
  exact Nat.ne_of_gt (Nat.div_pos m (Nat.pow_pos (by decide)))

#print axioms no_bad_prune
end TenProjection

