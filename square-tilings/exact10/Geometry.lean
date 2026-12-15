import Problem
import Sound
import SizeBound

namespace A365236
open TenProjection
set_option maxHeartbeats 1000000

abbrev Tiles := List Square
def Proper (W H : Nat) (l : Tiles) :=
  ∀ s ∈ l, 0 < s.side ∧ s.x+s.side ≤ W ∧ s.y+s.side ≤ H

def At (l : Tiles) (x y : Nat) := (l.filter fun s => covers s x y).length

structure Tiling (W H : Nat) (l : Tiles) : Prop where
  proper : Proper W H l
  once : ∀ x y, x<W → y<H → At l x y = 1

def swapXY (s : Square) : Square := ⟨s.y,s.x,s.side⟩

theorem swap_covers (s : Square) (x y : Nat) : covers (swapXY s) x y = covers s y x := by
  simp only [covers,swapXY]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega

theorem Tiling.swap {W H : Nat} {l : Tiles} (t : Tiling W H l) :
    Tiling H W (l.map swapXY) := by
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have p := t.proper r hr
    exact ⟨p.1,p.2.2,p.2.1⟩
  · intro x y hx hy
    rw [At,List.filter_map,List.length_map]
    have sub : ((fun s => covers s x y) ∘ swapXY) = fun s => covers s y x :=
      funext fun s => swap_covers s x y
    rw [sub]
    exact t.once y x hy hx

theorem Tiling.perm {W H : Nat} {l l' : Tiles} (t : Tiling W H l)
    (p : l.Perm l') : Tiling W H l' := by
  constructor
  · exact fun s hs => t.proper _ (p.mem_iff.mpr hs)
  · intro x y hx hy
    exact ((p.filter (fun s => covers s x y)).length_eq.symm).trans (t.once x y hx hy)

def sigma : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sigma n f + f n

theorem sigma_add (n : Nat) (f g : Nat → Nat) :
    sigma n (fun i => f i + g i) = sigma n f + sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma,sigma,sigma,ih];omega

theorem sigma_eq {n : Nat} {f g : Nat → Nat} (e : ∀ i, i<n → f i=g i) :
    sigma n f = sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sigma,sigma,e n (Nat.lt_succ_self n),ih (fun i hi => e i (by omega))]

theorem sigma_const (n a : Nat) : sigma n (fun _ => a) = n*a := by
  induction n with
  | zero => rw [sigma,Nat.zero_mul]
  | succ n ih => rw [sigma, ih,Nat.succ_mul]

theorem sigma_unit (n a s : Nat) :
    sigma n (fun i => if a ≤ i ∧ i<a+s then 1 else 0) = min s (n-a) := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma,ih];split <;> omega

theorem sigma_interval {n a s : Nat} (within : a+s≤n) (c : Nat) :
    sigma n (fun i => if a ≤ i ∧ i<a+s then c else 0) = s*c := by
  have scale (m : Nat) :
      sigma m (fun i => if a ≤ i ∧ i<a+s then c else 0) =
      sigma m (fun i => if a ≤ i ∧ i<a+s then 1 else 0)*c := by
    induction m with
    | zero => simp [sigma]
    | succ m ih =>
      rw [sigma,sigma,ih,Nat.add_mul]; split <;> simp
  rw [scale,sigma_unit,Nat.min_eq_left (by omega)]

theorem tile_width {s : Square} {W : Nat} (fit : s.x+s.side≤W) (t : Nat) :
    sigma W (fun i => if covers s i t then 1 else 0) =
      if s.y ≤ t ∧ t < s.y+s.side then s.side else 0 := by
  by_cases ok : s.y ≤ t ∧ t < s.y+s.side
  · rw [if_pos ok]
    have cols := sigma_interval fit 1
    simp only [covers,decide_eq_true_eq,ok,and_true]
    simpa only [Nat.mul_one] using cols
  · rw [if_neg ok]
    simp only [covers,decide_eq_true_eq,ok,and_false,if_false,sigma_const,Nat.mul_zero]

def jobs (l : Tiles) : Jobs := l.map fun s => ⟨s.y,s.side⟩
theorem lengths_jobs (l : Tiles) : lengths (jobs l) = l.map Square.side := by
  rw [lengths,jobs,List.map_map]
  rfl

theorem cells_cons (s : Square) (l : Tiles) (x y : Nat) :
    At (s::l) x y = (if covers s x y then 1 else 0) + At l x y := by
  rw [At,At,List.filter_cons];split <;> simp [Nat.add_comm]

theorem row_identity {W H : Nat} {l : Tiles} (p : Proper W H l) (y : Nat) :
    sigma W (fun x => At l x y) = occ (jobs l) y := by
  induction l with
  | nil =>
    change sigma W (fun _ => 0) = 0
    rw [sigma_const,Nat.mul_zero]
  | cons s l ih =>
    have fit := (p s (.head _)).2.1
    have q : Proper W H l := fun k hk => p k (.tail _ hk)
    have e : (fun x => At (s::l) x y) =
        (fun x => (if covers s x y then 1 else 0)+At l x y) := funext fun x => cells_cons s l x y
    rw [e,sigma_add W (fun x => if covers s x y then 1 else 0) (fun x => At l x y),
        tile_width fit,ih q]
    rfl

theorem Tiling.rows {W H : Nat} {l : Tiles} (til : Tiling W H l) :
    ∀ y, y<H → occ (jobs l) y = W := by
  intro y hy
  rw [← row_identity til.proper, sigma_eq (g:=fun _ => 1) (fun x hx => til.once x y hx hy),
     sigma_const,Nat.mul_one]

def area : List Nat → Nat
  | [] => 0
  | x::xs => x*x + area xs

theorem area_append (xs ys : List Nat) : area (xs++ys) = area xs + area ys := by
  induction xs with
  | nil => simp [area]
  | cons x xs ih => rw [List.cons_append,area,ih,area,Nat.add_assoc]

theorem area_formula {W H : Nat} {l : Tiles} (p : Proper W H l) :
    sigma H (occ (jobs l)) = area (l.map Square.side) := by
  induction l with
  | nil =>
    change sigma H (fun _ => 0) = 0
    rw [sigma_const,Nat.mul_zero]
  | cons s l ih =>
    have fit := (p s (.head _)).2.2
    have q : Proper W H l := fun k hk => p k (.tail _ hk)
    have e : occ (jobs (s::l)) = fun t =>
      (if s.y≤t ∧ t<s.y+s.side then s.side else 0) + occ (jobs l) t := by
      funext t; rfl
    rw [e,sigma_add H (fun t => if s.y≤t ∧ t<s.y+s.side then s.side else 0) (occ (jobs l)),
        sigma_interval fit,ih q,List.map_cons,area]

theorem Tiling.areaEq {W H : Nat} {l : Tiles} (t : Tiling W H l) :
    W*H = area (l.map Square.side) := by
  rw [← area_formula t.proper, sigma_eq (g:=fun _ => W) t.rows, sigma_const,Nat.mul_comm]

theorem Tiling.sweep {W H : Nat} {l : Tiles} (til : Tiling W H l)
    (small : W<128) (bound : l.length≤12) :
    TenProjection.sweep (l.map Square.side) W H = true := by
  have fit : Fits H (jobs l) := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    have z := til.proper s hs
    exact ⟨z.1,z.2.2⟩
  have n : (jobs l).length ≤ 12 := by rw [jobs,List.length_map]; exact bound
  rw [← lengths_jobs]
  exact sweep_ok small fit n til.rows

end A365236

