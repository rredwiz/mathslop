import Geometry
namespace A365236
set_option maxHeartbeats 1000000

theorem sortMandatory {target : List Nat} (nd : target.Nodup) {l : Tiles}
    (inc : ∀ i ∈ target, ∃ s ∈ l, s.side = i) :
    ∃ m e : Tiles, l.Perm (e++m) ∧ m.map Square.side = target := by
  induction target generalizing l with
  | nil => exact ⟨[],l,by simp,rfl⟩
  | cons i target ih =>
    obtain ⟨s,hs,size⟩ := inc i (.head _)
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hs
    have p := List.nodup_cons.mp nd
    have rest : ∀ a ∈ target, ∃ r ∈ pre++post, r.side = a := by
      intro a ha
      obtain ⟨r,hr,hrsize⟩ := inc a (.tail _ ha)
      refine ⟨r,?_,hrsize⟩
      cases List.mem_append.mp hr with
      | inl u => exact List.mem_append.mpr (.inl u)
      | inr u =>
        cases List.mem_cons.mp u with
        | inl v =>
          subst r; have z : a = i := hrsize.symm.trans size
          exact False.elim (p.1 (z ▸ ha))
        | inr v => exact List.mem_append.mpr (.inr v)
    obtain ⟨m,e,p',sizes⟩ := ih p.2 rest
    exact ⟨s::m,e,List.perm_middle.trans (List.perm_cons_append_cons s p'),
      by rw [List.map_cons,size,sizes]⟩

theorem normalized {n k : Nat} (h : Feasible n k) (target : List Nat)
    (nd : target.Nodup) (pos : ∀ i ∈ target, 1 ≤ i ∧ i ≤ n)
    (count : target.length = n) :
    ∃ (W H : Nat) (m e : Tiles), W ≤ H ∧ Tiling W H (e++m) ∧
      m.map Square.side = target ∧ e.length = k := by
  obtain ⟨w,h,l,_,_,len,mandatory,inside,once⟩ := h
  have til : Tiling w h l := by
    refine ⟨?_,fun x y hx hy => once ⟨x,hx⟩ ⟨y,hy⟩⟩
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp inside s hs)
  have inc : ∀ i ∈ target, ∃ s ∈ l, s.side = i := by
    intro i hi
    have ok := pos i hi
    obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp (mandatory ⟨i-1,by omega⟩)
    have q : s.side = i-1+1 := of_decide_eq_true eq
    exact ⟨s,hs,by omega⟩
  obtain ⟨m,e,p,mapped⟩ := sortMandatory nd inc
  have ek : e.length = k := by
    have mlen := congrArg List.length mapped
    rw [List.length_map,count] at mlen
    rw [p.length_eq,List.length_append,mlen] at len; omega
  cases Nat.le_total w h with
  | inl le => exact ⟨w,h,m,e,le,til.perm p,mapped,ek⟩
  | inr le =>
    have swapped := (til.perm p).swap
    rw [List.map_append] at swapped
    exact ⟨h,w,m.map swapXY,e.map swapXY,le,swapped,
      by rw [List.map_map];exact mapped,by rw [List.length_map,ek]⟩

def cp (s : Square) : TenBound.Square := ⟨s.x,s.y,s.side⟩
def dummy : TenBound.Square := ⟨0,0,0⟩

theorem dummyInside (w h : Nat) : TenBound.Inside w h dummy :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩
theorem dummyApart (s : TenBound.Square) : TenBound.Apart dummy s :=
  .inl (.inl (Nat.zero_le _))

def OnceAtMost (w h : Nat) (l : Tiles) :=
  ∀ x y, x<w → y<h → At l x y ≤ 1

theorem Tiling.atMost {W H : Nat} {l : Tiles} (t : Tiling W H l) :
    OnceAtMost W H l :=
  fun x y u v => Nat.le_of_eq (t.once x y u v)

theorem OnceAtMost.tail {W H : Nat} {s : Square} {l : Tiles}
    (t : OnceAtMost W H (s::l)) : OnceAtMost W H l := by
  intro x y u v
  have e := t x y u v
  rw [cells_cons] at e
  omega

theorem Proper.tail {W H : Nat} {s : Square} {l : Tiles}
    (t : Proper W H (s::l)) : Proper W H l :=
  fun r hr => t r (.tail _ hr)

theorem Proper.inBox {W H : Nat} {s : Square} {l : Tiles}
    (t : Proper W H (s::l)) : TenBound.Inside W H (cp s) :=
  (t s (.head _)).2

theorem OnceAtMost.apart {W H : Nat} {s q : Square} {l : Tiles}
    (t : OnceAtMost W H (s::l)) (ok : Proper W H (s::l)) (hq : q ∈ l) :
    TenBound.Apart (cp s) (cp q) := by
  have hs := ok s (.head _)
  have hq' := ok q (.tail _ hq)
  unfold TenBound.Apart TenBound.Separate
  simp only [cp]
  apply Classical.byContradiction
  intro bad
  let x := max s.x q.x
  let y := max s.y q.y
  have p : covers s x y = true := by
    rw [covers,decide_eq_true_eq]; unfold x y;omega
  have p' : covers q x y = true := by
    rw [covers,decide_eq_true_eq]; unfold x y;omega
  have w := t x y (by unfold x;omega) (by unfold y;omega)
  have pos : 0 < At l x y :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hq,p'⟩)
  rw [cells_cons,if_pos p] at w
  omega

end A365236

