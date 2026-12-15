import CertificateOptimized

/-!
At the 28th candidate there are exactly nine completions up to swapping y and z.
The finite factor test below refutes every other possibility, without a bound
on the original y or z. Rebuild CertificateOptimized.olean first, using Lean 4.19.
-/
namespace ESCertificate

namespace Nine

def first : Nat := 29986345780
def B : Nat := 3596723729622410852020

def pairs : List (Nat × Nat) :=
  [(32402916483084789145, 156840613159754015534034689950060892),
   (32402916483084967483, 5674407133131507914172568716666620),
   (32402916483120456745, 29431528084054542742176124164188),
   (32402916484070819947, 1064816500901510724937970433020),
   (32402916488199077140, 205296929595770337295533611390),
   (32402916569531905340, 12145563256680939078343355815),
   (32402943737161182100, 38524507832334276444221150),
   (32403377159802659900, 2279177312707817780833975),
   (33156219154073968760, 1426197253135369860280)]

private instance isSolution (n x y z : Nat) : Decidable (Solution n x y z) := by
  unfold Solution
  infer_instance

private theorem sound : ∀ y z, (y,z) ∈ pairs → y ≤ z ∧ Solution target first y z := by
  have hall : pairs.all (fun r => decide
      (r.1 ≤ r.2 ∧ Solution target first r.1 r.2)) = true := by decide +kernel
  intro y z h
  exact of_decide_eq_true (List.all_eq_true.mp hall (y,z) h)

private def sq (p : Nat) := [1, p, p*p]

private theorem square_cases {p d : Nat} (hp : Atomic p) (h : d ∣ p*p) :
    d ∈ sq p := by
  obtain ⟨i, j, hi, hj, he⟩ := Nat.dvd_mul.mp h
  rw [← he]
  rcases hp i hi with h1 | h1 <;> rcases hp j hj with h2 | h2 <;> simp [sq, h1, h2]

private theorem sixteen_cases {d : Nat} (h : d ∣ 16) :
    d ∈ [1,2,4,8,16] := by
  have finite : ∀ t : Fin 17, t.val ∣ 16 → t.val ∈ [1,2,4,8,16] := by decide +kernel
  exact finite ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

private theorem atom5 : Atomic 5 :=
  atomic_of_avoid (N := 5) (hi := 3) (by decide) (by decide)
    (Nat.dvd_refl _) (trial_sound (depth := 0) (by decide +kernel))
private theorem atom73 : Atomic 73 :=
  atomic_of_avoid (N := 73) (hi := 10) (by decide) (by decide)
    (Nat.dvd_refl _) (trial_sound (depth := 3) (by decide +kernel))
private theorem atom691 : Atomic 691 :=
  atomic_of_avoid (N := 691) (hi := 34) (by decide) (by decide)
    (Nat.dvd_refl _) (trial_sound (depth := 5) (by decide +kernel))
private theorem atom29723 : Atomic 29723 :=
  atomic_of_avoid (N := 29723) (hi := 258) (by decide) (by decide)
    (Nat.dvd_refl _) (trial_sound (depth := 8) (by decide +kernel))

private def accept (d : Nat) : Bool :=
  decide (B < d) || (d+B)%111 != 0 || (pairs.map Prod.fst).contains ((d+B)/111)

set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem table :
    (sq target).all (fun i => [1,2,4,8,16].all (fun j =>
      (sq 5).all (fun k => (sq 73).all (fun l =>
        (sq 691).all (fun m => (sq 29723).all (fun n =>
          accept (i*j*k*l*m*n))))))) = true := by decide +kernel

private theorem table_covers {d : Nat} (hd : d ∣ B*B) : accept d = true := by
  have iden : B*B = target*target*16*(5*5)*(73*73)*(691*691)*(29723*29723) := by
    decide +kernel
  rw [iden] at hd
  obtain ⟨m',n,hm',hn,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨l',m,hl',hm,rfl⟩ := Nat.dvd_mul.mp hm'
  obtain ⟨k',l,hk',hl,rfl⟩ := Nat.dvd_mul.mp hl'
  obtain ⟨j',k,hj',hk,rfl⟩ := Nat.dvd_mul.mp hk'
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hj'
  have t1 := List.all_eq_true.mp table i (square_cases targetPrime.2 hi)
  have t2 := List.all_eq_true.mp t1 j (sixteen_cases hj)
  have t3 := List.all_eq_true.mp t2 k (square_cases atom5 hk)
  have t4 := List.all_eq_true.mp t3 l (square_cases atom73 hl)
  have t5 := List.all_eq_true.mp t4 m (square_cases atom691 hm)
  exact List.all_eq_true.mp t5 n (square_cases atom29723 hn)

private theorem reduced {y z : Nat} (h : Solution target first y z) :
    B ≤ 111*y ∧ (111*y-B)*z = B*y := by
  obtain ⟨_, _, hz, he⟩ := h
  have rel : (4*first-target)*y*z = target*first*y + target*first*z := by
    rw [Nat.sub_mul, Nat.sub_mul, he, Nat.mul_add, Nat.mul_assoc target y z,
        Nat.add_sub_cancel_right, Nat.mul_add,
        Nat.mul_assoc target first y, Nat.mul_assoc target first z]
  change 111*y*z = B*y+B*z at rel
  exact ⟨Nat.le_of_mul_le_mul_right (by rw [rel]; exact Nat.le_add_left _ _) hz,
    by rw [Nat.sub_mul, rel, Nat.add_sub_cancel]⟩

private theorem complete {y z : Nat} (hyz : y ≤ z) (h : Solution target first y z) :
    (y,z) ∈ pairs := by
  obtain ⟨hle, hrel⟩ := reduced h
  let d := 111*y-B
  have hd : d ∣ B*B := by
    have h1 : d ∣ B*y := hrel ▸ Nat.dvd_mul_right d z
    have h2 : d ∣ B*(111*y) := by
      rw [Nat.mul_left_comm]
      exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
    have h3 := Nat.dvd_sub h2 (Nat.dvd_mul_left d B)
    rw [← Nat.mul_sub, show 111*y-d = B from Nat.sub_sub_self hle] at h3
    exact h3
  have hsmall : d ≤ B :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq hrel) (Nat.mul_le_mul_left B hyz)) h.2.2.1
  have hmem := table_covers hd
  unfold accept at hmem
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.contains_iff_mem] at hmem
  have he : d+B = 111*y := Nat.sub_add_cancel hle
  rw [he, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 111)] at hmem
  have hy : y ∈ pairs.map Prod.fst := hmem.resolve_left (by
    rintro (hbad | hbad)
    · exact Nat.not_lt_of_ge hsmall hbad
    · exact hbad rfl)
  obtain ⟨⟨y', z'⟩, hpair, hy'⟩ := List.mem_map.mp hy
  change y' = y at hy'
  subst y'
  have hz' := (reduced (sound _ _ hpair).2).2
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    intro h0
    have hpos := Nat.mul_pos (by decide +kernel : 0 < B) h.2.1
    change d*z = B*y at hrel
    rw [h0, Nat.zero_mul] at hrel
    omega)
  have hz : z = z' := Nat.mul_left_cancel hdpos (hrel.trans hz'.symm)
  exact hz.symm ▸ hpair

theorem exactlyNine :
    pairs.length = 9 ∧ pairs.Nodup ∧
    (∀ y z, (y,z) ∈ pairs ↔ y ≤ z ∧ Solution target first y z) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro y z
  exact ⟨sound y z, fun h => complete h.1 h.2⟩

#print axioms exactlyNine
end Nine
end ESCertificate

