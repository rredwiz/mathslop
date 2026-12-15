import JobPoly

namespace TenProjection
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def occ : Jobs → Nat → Nat
  | [], _ => 0
  | j::xs, t => (if j.start ≤ t ∧ t < j.start+j.size then j.size else 0) + occ xs t

def profile (xs ys : Jobs) (t : Nat) := occ xs t + occ ys t

def Fits (h : Nat) (xs : Jobs) :=
  ∀ j ∈ xs, 0 < j.size ∧ j.start + j.size ≤ h

def Later (xs : Jobs) := ∀ j ∈ xs, 0 < j.start

def step (j : Job) : Job := ⟨j.start-1,j.size⟩

/-- Encodes the unplaced row widths starting with the low base-128 digit. -/
def mass : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | h+1, u => u 0 + 128 * mass h (fun i => u (i+1))

theorem mass_eq {h : Nat} {u v : Nat → Nat} (p : ∀ t, t < h → u t = v t) :
    mass h u = mass h v := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    rw [mass,mass,p 0 (Nat.succ_pos _),ih (u := fun t => u (t+1))
       (v := fun t => v (t+1)) (fun t ht => p (t+1) (Nat.succ_lt_succ ht))]

theorem mass_add (h : Nat) (u v : Nat → Nat) :
    mass h (fun i => u i + v i) = mass h u + mass h v := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    rw [mass,mass,mass,ih (fun t => u (t+1)) (fun t => v (t+1))]
    omega

theorem mass_flat (w h : Nat) : w + 127 * mass h (fun _ => w) = w * 128^h := by
  induction h with
  | zero => simp [mass]
  | succ h ih =>
    rw [mass,Nat.pow_succ,← Nat.mul_assoc,← ih]
    omega

theorem mass_zero (h : Nat) : mass h (fun _ => 0) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [mass,ih]

theorem mass_prefix {s h : Nat} (hs : s ≤ h) (w : Nat) :
    w + 127*mass h (fun t => if t < s then w else 0) = w*128^s := by
  induction s generalizing h with
  | zero =>
    have z : (fun t : Nat => if t < 0 then w else 0) = fun _ => 0 := by
      funext t; simp
    rw [z,mass_zero]; simp
  | succ s ih =>
    cases h with
    | zero => omega
    | succ h =>
      have r := ih (Nat.le_of_succ_le_succ hs)
      rw [mass,if_pos (Nat.succ_pos _),Nat.pow_succ,← Nat.mul_assoc,← r]
      have e : (fun t : Nat => if t+1 < s+1 then w else 0) =
          fun t => if t < s then w else 0 := by
        funext t; simp
      rw [e]; omega

theorem occ_append (xs ys : Jobs) (t : Nat) :
    occ (xs++ys) t = occ xs t + occ ys t := by
  induction xs with
  | nil => simp [occ]
  | cons j xs ih => rw [List.cons_append,occ,occ,ih,Nat.add_assoc]

theorem occ_zero {xs : Jobs} {h : Nat} (ok : Fits h xs) :
    occ xs 0 = gap xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have pj := (ok j (.head _)).1
    have ok' : Fits h xs := fun k hk => ok k (.tail _ hk)
    rw [occ,gap,ih ok']
    split <;> split <;> omega

theorem occ_later {xs : Jobs} (later : Later xs) : occ xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have pj := later j (.head _)
    rw [occ,ih (fun k hk => later k (.tail _ hk)), if_neg (by omega)]

theorem waiting {xs : Jobs} {h : Nat} (ok : Fits h xs) (zero : gap xs = 0) :
    Later xs := by
  induction xs with
  | nil => intro j hj; cases hj
  | cons j xs ih =>
    have pj := (ok j (.head _)).1
    have ok' : Fits h xs := fun k hk => ok k (.tail _ hk)
    rw [gap] at zero
    split at zero
    · omega
    · intro k hk; cases List.mem_cons.mp hk with
      | inl e => subst k; omega
      | inr m => exact ih ok' zero k m

theorem occ_step {xs : Jobs} (later : Later xs) (t : Nat) :
    occ (xs.map step) t = occ xs (t+1) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have pj := later j (.head _)
    rw [List.map_cons,occ,occ,ih (fun k hk => later k (.tail _ hk))]
    simp only [step]
    split <;> split <;> omega

theorem fits_step {xs : Jobs} {h : Nat} (ok : Fits (h+1) xs)
    (later : Later xs) : Fits h (xs.map step) := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  have hk1 := later k hk
  have hk2 := ok k hk
  simp only [step]; omega

theorem length_step (xs : Jobs) : lengths (xs.map step) = lengths xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    change j.size :: lengths (xs.map step) = j.size :: lengths xs
    rw [ih]

theorem len_append (xs ys : Jobs) : lengths (xs++ys) = lengths xs ++ lengths ys :=
  List.map_append

theorem noJobs {xs : Jobs} (ok : Fits 0 xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons j xs => have H := ok j (.head _); omega

structure State (w h due : Nat) (xs ys : Jobs) : Prop where
  compact : w < 128
  fitX : Fits h xs
  fitY : Fits h ys
  waitY : Later ys
  upper : ∀ t, profile xs ys t ≤ w
  balance : due + 127 * mass h (profile xs ys) = w * 128^h

theorem State.current {w h due : Nat} {xs ys : Jobs}
    (st : State w (h+1) due xs ys) : due % 128 = gap xs := by
  have width : profile xs ys 0 = gap xs := by
    rw [profile,occ_zero st.fitX,occ_later st.waitY,Nat.add_zero]
  have lo := st.upper 0
  rw [width] at lo
  have hi := st.compact
  have B := st.balance
  rw [mass,width,Nat.pow_succ,← Nat.mul_assoc] at B
  omega

end TenProjection

