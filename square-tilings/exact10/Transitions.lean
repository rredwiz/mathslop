import Profiles
namespace TenProjection
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem State.skip {w h due : Nat} {j : Job} {xs ys : Jobs}
    (st : State w h due (j::xs) ys) (hj : j.start > 0) : State w h due xs (j::ys) := by
  have eq : profile xs (j::ys) = profile (j::xs) ys := by
    funext i; rw [profile,profile,occ,occ]; omega
  refine ⟨st.compact,fun k hk => st.fitX k (.tail _ hk),?_,?_,?_,?_⟩
  · intro k hk; cases List.mem_cons.mp hk with
    | inl e => subst k; exact st.fitX j (.head _)
    | inr e => exact st.fitY k e
  · intro k hk; cases List.mem_cons.mp hk with
    | inl e => subst k; exact hj
    | inr e => exact st.waitY k e
  · rw [eq]; exact st.upper
  · rw [eq]; exact st.balance

theorem State.advance {w h due : Nat} {xs ys : Jobs}
    (st : State w (h+1) due xs ys) (empty : gap xs = 0) :
    State w h (due >>> 7) ((ys++xs).map step) [] := by
  have late : Later (ys++xs) := by
    intro j hj
    cases List.mem_append.mp hj with
    | inl hy => exact st.waitY _ hy
    | inr hx => exact waiting st.fitX empty _ hx
  have ok : Fits (h+1) (ys++xs) := by
    intro j hj
    cases List.mem_append.mp hj with
    | inl hy => exact st.fitY _ hy
    | inr hx => exact st.fitX _ hx
  have eq : profile ((ys++xs).map step) [] = fun t => profile xs ys (t+1) := by
    funext t; rw [profile,profile,occ_step late,occ_append,occ,Nat.add_zero,Nat.add_comm]
  refine ⟨st.compact,fits_step ok late,(fun j hj => nomatch hj),(fun j hj => nomatch hj),?_,?_⟩
  · intro t; rw [eq]; exact st.upper (t+1)
  · have zero : profile xs ys 0 = 0 := by
      rw [profile,occ_zero st.fitX,empty,occ_later st.waitY]
    have B := st.balance
    rw [mass,zero,Nat.pow_succ,← Nat.mul_assoc] at B
    rw [eq,Nat.shiftRight_eq_div_pow]
    change due / 128 + 127 * mass h (fun t => profile xs ys (t+1)) = w*128^h
    omega

theorem State.take {w h due : Nat} {j : Job} {xs ys : Jobs}
    (st : State w (h+1) due (j::xs) ys) (now : j.start = 0) :
    State w (h+1) (due-j.size+(j.size <<< (7*j.size))) xs ys := by
  have okj := st.fitX j (.head _)
  have hs : j.size ≤ h+1 := by omega
  have eq : profile (j::xs) ys =
      fun t => (if t<j.size then j.size else 0) + profile xs ys t := by
    funext t; simp [profile,occ,now,Nat.add_assoc]
  refine ⟨st.compact,fun k hk => st.fitX k (.tail _ hk),st.fitY,st.waitY,?_,?_⟩
  · intro t; have q := st.upper t; rw [eq] at q; dsimp only at q; omega
  · have C := st.current
    rw [gap,if_pos now] at C
    have B := st.balance
    rw [eq,mass_add _ (fun t => if t<j.size then j.size else 0) (profile xs ys)] at B
    have m := mass_prefix hs j.size
    rw [Nat.shiftLeft_eq,Nat.pow_mul]
    change due-j.size+j.size*128^j.size + 127 * mass (h+1) (profile xs ys) = _
    omega

theorem initial {w h : Nat} {xs : Jobs} (small : w < 128)
    (ok : Fits h xs) (rows : ∀ t, t < h → occ xs t = w) :
    State w h w xs [] := by
  have prof : ∀ t, t<h → profile xs [] t = w := by
    intro t ht; rw [profile,occ,rows t ht,Nat.add_zero]
  refine ⟨small, ok, (fun j hj => nomatch hj), (fun j hj => nomatch hj),?_,?_⟩
  · intro t
    cases Nat.lt_or_ge t h with
    | inl lt => exact Nat.le_of_eq (prof t lt)
    | inr ge =>
      rw [profile,occ,Nat.add_zero]
      suffices z : occ xs t = 0 by rw [z]; exact Nat.zero_le _
      clear prof rows
      induction xs with
      | nil => rfl
      | cons j xs ih =>
        have k := ok j (.head _)
        rw [occ,ih (fun j hj => ok j (.tail _ hj)),if_neg (by omega)]
  · rw [mass_eq (u:=profile xs []) (v:=fun _ => w) prof]; exact mass_flat w h

end TenProjection

