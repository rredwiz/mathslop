import Ladder
/-!
A graph-theoretic proof of the one-vertex-deletion cycle lower bound,
without taking a published theorem as an axiom. The graph, adjacency,
and undirected cycle-step encoding are exactly those of Ladder.lean.
Here n denotes cycle length. We allow n ≥ 3 and count all vertices
that occur on at least one n-cycle. We use cycle intersection only
after showing this count is strictly below 2*n.
-/
namespace LadderLower
open Classical
open Ladder (Adj steps support)
noncomputable section
abbrev Node := Ladder.V
abbrev Edges := Ladder.Graph
theorem sym {E : Edges} {x y : Node} (h : Adj E x y) : Adj E y x := h.symm

def Cycle (E : Edges) (n : Nat) (c : List Node) : Prop :=
  c.length = n ∧ c.Nodup ∧ 3 ≤ n ∧ (∀ ab ∈ steps c, Adj E ab.1 ab.2)

def Stable (E : Edges) (n : Nat) : Prop :=
  ∀ x : Node, ∃ c, Cycle E n c ∧ x ∉ c

variable {E : Edges} {n : Nat} {x y z a b : Node} {c t : List Node}

theorem steps_cons (x : Node) (t : List Node) :
    steps (x::t) = (x::t).zip (t ++ [x]) := by simp [steps]

theorem zipEnd (a b : Node) (t : List Node) :
    (a::(t++[b])).zip ((t++[b])++[a]) =
       (a::t).zip (t++[b]) ++ [(b,a)] := by
  change ((a::t)++[b]).zip ((t++[b])++[a]) = _
  rw [List.zip_append (by simp)]
  rfl

theorem turn (h : Cycle E n (x::y::t)) : Cycle E n (y::(t++[x])) := by
  obtain ⟨len, nd, legal, edges⟩ := h
  rw [steps_cons] at edges
  simp only [List.cons_append,List.zip_cons_cons, List.mem_cons] at edges
  refine ⟨by simpa [Nat.add_comm] using len, ?_, ?_, ?_⟩
  · have ⟨hx, ht⟩ := List.nodup_cons.mp nd
    change ((y::t)++[x]).Nodup
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨ht,by simp,?_⟩
    rintro v hv w hw
    have hwe := List.mem_singleton.mp hw
    exact fun hvw => hx ((hvw.trans hwe) ▸ hv)
  · exact legal
  · intro p hp
    rw [steps_cons, zipEnd] at hp
    apply edges
    exact (List.mem_append.mp hp).elim Or.inr (fun r => Or.inl (List.mem_singleton.mp r))

theorem rotate (l : List Node) (h : Cycle E n (l++x::t)) :
    Cycle E n (x::(t++l)) := by
  induction l generalizing t with
  | nil => simpa using h
  | cons a l ih =>
    have h' : Cycle E n ((l++x::t)++[a]) := by
      cases hq : l++x::t with
      | nil => simp at hq
      | cons y ys =>
        change Cycle _ _ (a::(l++x::t)) at h
        rw [hq] at h
        exact turn h
    rw [List.append_assoc, List.cons_append] at h'
    simpa using ih h'

theorem start (h : Cycle E n c) (hx : x ∈ c) :
    ∃ l, Cycle E n (x::l) ∧ ∀ y, y ∈ c ↔ y = x ∨ y ∈ l := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨t++s,rotate s h,?_⟩
  intro y
  simp only [List.mem_append,List.mem_cons]
  simp [or_comm,or_assoc,or_left_comm]

theorem neighbors (h : Cycle E n c) (hx : x ∈ c) :
    ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ Adj E x a ∧ Adj E x b := by
  obtain ⟨l, ⟨len,nd,bound,ed⟩,mem⟩ := start h hx
  cases l with
  | nil => simp at len; omega
  | cons a l =>
    have hn : l ≠ [] := by intro he; simp [he] at len; omega
    have hex : ∃ t b, l=t++[b] := by
      cases hrev : l.reverse with
      | nil => simp at hrev; contradiction
      | cons b t => exact ⟨t.reverse,b,by simpa using congrArg List.reverse hrev⟩
    obtain ⟨t,b,rfl⟩ := hex
    have hb : b ∈ t++[b] := by simp
    obtain ⟨hx',nd'⟩ := List.nodup_cons.mp nd
    refine ⟨a,(mem a).mpr (by simp), b,(mem b).mpr (by simp), ?_, ?_, ?_, ?_, ?_⟩
    · intro eq; exact (List.nodup_cons.mp nd').1 (eq.symm ▸ hb)
    · intro eq; exact hx' (by simp [eq])
    · intro eq; exact hx' (by simp [eq])
    · exact ed (x,a) (by simp [steps_cons])
    · apply sym
      apply ed (b,x)
      rw [steps_cons]
      change (b,x) ∈ ((x::a::t)++[b]).zip ((a::(t++[b]))++[x])
      rw [List.zip_append (by simp)]
      simp

theorem pathConst (P : Node → Prop)
    (ed : ∀ p ∈ (a::t).zip (t++[b]), Adj E p.1 p.2)
    (closed : ∀ v ∈ a::t, ∀ w ∈ a::t, Adj E v w → (P v ↔ P w)) :
    ∀ x ∈ a::t, P a ↔ P x := by
  induction t generalizing a with
  | nil => simp
  | cons y ys ih =>
    have hadj := ed (a,y) (by simp)
    have step := closed a (by simp) y (by simp) hadj
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Iff.rfl
    · apply step.trans
      apply ih (a:=y) _ _ x hx
      · intro p hp; exact ed p (by simp [hp])
      · intro u hu v hv; exact closed u (by simp [hu]) v (by simp [hv])

/-- A simple cycle remains connected after deleting any one of its vertices:
    any marking that spreads along edges away from b reaches all other vertices. -/
theorem spread (h : Cycle E n c) (hb : b ∈ c) (P : Node → Prop)
    (closed : ∀ v ∈ c, v ≠ b → ∀ w ∈ c, w ≠ b → Adj E v w → P v → P w)
    (hx : x ∈ c) (hxb : x ≠ b) (px : P x) :
    ∀ y ∈ c, y ≠ b → P y := by
  obtain ⟨l, ⟨len,nd,bound,ed⟩,mem⟩ := start h hb
  cases l with
  | nil => simp at len; omega
  | cons a t =>
    have incl : ∀ v ∈ a::t, v ∈ c ∧ v ≠ b := by
      intro v hv
      exact ⟨(mem v).mpr (Or.inr hv),fun e => (List.nodup_cons.mp nd).1 (e ▸ hv)⟩
    have hp : ∀ v ∈ a::t, P a ↔ P v := by
      apply pathConst (E:=E) (b:=b) P
      · intro p hmem; exact ed p (by simp [steps_cons,hmem])
      · intro v hv w hw adj
        have ⟨vc,vb⟩ := incl v hv
        have ⟨wc,wb⟩ := incl w hw
        exact ⟨closed v vc vb w wc wb adj,closed w wc wb v vc vb (sym adj)⟩
    intro y hy hyb
    exact (hp y (((mem y).mp hy).resolve_left hyb)).mp
      ((hp x (((mem x).mp hx).resolve_left hxb)).mpr px)

-- Tiny nonnegative finite sums. Only Std is needed.
def S (l : List Node) (f : Node → Nat) := (l.map f).sum
def one (P : Prop) : Nat := if P then 1 else 0
variable {V : List Node} {f g : Node → Nat}
@[simp] theorem S_nil (f : Node → Nat) : S [] f = 0 := rfl
@[simp] theorem S_cons (a : Node) (l : List Node) (f : Node → Nat) :
    S (a::l) f = f a + S l f := by simp [S]
theorem S_add (l : List Node) (f g : Node → Nat) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [S_cons,ih]; omega
theorem S_mul (l : List Node) (k : Nat) (f : Node → Nat) :
    S l (fun x => k * f x) = k * S l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [S_cons,ih, Nat.mul_add]
theorem S_const (l : List Node) (k : Nat) :
    S l (fun _ => k) = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.mul_add,Nat.add_comm]
theorem S_mono (h : ∀ x ∈ V, f x ≤ g x) : S V f ≤ S V g := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [S_cons,S_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem S_swap (V W : List Node) (F : Node → Node → Nat) :
    S V (fun x => S W (F x)) = S W (fun y => S V (fun x => F x y)) := by
  induction V with
  | nil => simp [S_const]
  | cons a l ih => simp only [S_cons,ih,S_add]
theorem S_one (nd : V.Nodup) (a : Node) :
    S V (fun x => one (a=x)) = one (a ∈ V) := by
  induction V with
  | nil => simp [one]
  | cons b t ih =>
    have ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rw [S_cons,ih ht]
    by_cases ha : a=b
    · simp [one,ha,hb]
    · simp [one,ha]
theorem S_mem (nd : V.Nodup) (hc : c.Nodup) (incl : ∀ x ∈ c, x ∈ V) :
    S V (fun x => one (x ∈ c)) = c.length := by
  calc
    _ = S V (fun x => S c (fun y => one (y=x))) := by
      congr 1
      funext x
      rw [← S_one hc]
      congr 1
      funext y
      simp [eq_comm]
    _ = S c (fun y => S V (fun x => one (y=x))) := (S_swap _ _ (fun x y => one (y=x)))
    _ = S c (fun _ => 1) := by
      apply Nat.le_antisymm
      · apply S_mono
        intro y hy; rw [S_one nd]; simp [one,incl y hy]
      · apply S_mono
        intro y hy; rw [S_one nd]; simp [one,incl y hy]
    _ = _ := by simp [S_const]

theorem S_two (nd : V.Nodup) (ha : a ∈ V) (hb : b ∈ V) (ne : a ≠ b)
    (fa : 1 ≤ f a) (fb : 1 ≤ f b) : 2 ≤ S V f := by
  have h : S V (fun y => one (a=y) + one (b=y)) ≤ S V f := by
    apply S_mono
    intro y hy
    by_cases ea : a=y
    · subst y; simpa [one,Ne.symm ne] using fa
    · by_cases eb : b=y
      · subst y; simpa [one,ne] using fb
      · simp [one,ea,eb]
  rw [S_add,S_one nd,S_one nd] at h
  simpa [one,ha,hb] using h

theorem S_three (nd : V.Nodup) (ha : a ∈ V) (hb : b ∈ V) (hz : z ∈ V)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (fa : 1 ≤ f a) (fb : 1 ≤ f b) (fz : 1 ≤ f z) : 3 ≤ S V f := by
  have h : S V (fun y => one (a=y) + one (b=y) + one (z=y)) ≤ S V f := by
    apply S_mono
    intro y hy
    by_cases ea : a=y
    · subst y; simpa [one,Ne.symm ab,Ne.symm az] using fa
    · by_cases eb : b=y
      · subst y; simpa [one,ab,Ne.symm bz] using fb
      · by_cases ez : z=y
        · subst y; simpa [one,az,bz] using fz
        · simp [one,ea,eb,ez]
  rw [S_add,S_add,S_one nd,S_one nd,S_one nd] at h
  simpa [one,ha,hb,hz] using h


def unique : List Node → List Node
| [] => []
| x::xs => if x ∈ unique xs then unique xs else x::unique xs

theorem unique_mem (V : List Node) (x : Node) : x ∈ unique V ↔ x ∈ V := by
  induction V with
  | nil => simp [unique]
  | cons a V ih =>
    rw [unique]
    split
    · rename_i h
      rw [List.mem_cons,←ih]
      exact ⟨Or.inr, fun z => z.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem unique_nd (V : List Node) : (unique V).Nodup := by
  induction V with
  | nil => simp [unique]
  | cons a V ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def vert (E : Edges) (n : Nat) : List Node :=
  (unique (support E)).filter fun x => decide (∃ c, Cycle E n c ∧ x ∈ c)

theorem simple (E : Edges) (n : Nat) : (vert E n).Nodup :=
  List.Nodup.sublist List.filter_sublist (unique_nd _)
theorem used (hx : x ∈ vert E n) : ∃ c, Cycle E n c ∧ x ∈ c :=
  of_decide_eq_true (List.mem_filter.mp hx).2
theorem incl (hc : Cycle E n c) (x : Node) (hx : x ∈ c) : x ∈ vert E n :=
  List.mem_filter.mpr ⟨(unique_mem _ x).mpr (Ladder.cycle_in_support E c hc.2.2.2 x hx),
    decide_eq_true ⟨c,hc,hx⟩⟩
theorem size (hc : Cycle E n c) :
    S (vert E n) (fun x => one (x ∈ c)) = n :=
  (S_mem (simple E n) hc.2.1 (incl hc)).trans hc.1

def deg (E : Edges) (V : List Node) (x : Node) :=
  S V fun y => one (Adj E x y)

theorem handshake (E : Edges) (nd : V.Nodup) :
    S V (deg E V) ≤ 2*E.length := by
  induction E with
  | nil =>
    have h : deg [] V = fun _ => 0 := by
      funext x
      simp [deg,one,Adj,S_const]
    simp [h,S_const]
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    have h : S V (deg ((u,v)::E) V) ≤
             S V (fun x => deg E V x + one (u=x) + one (v=x)) := by
      apply S_mono
      intro x _
      have h' : deg ((u,v)::E) V x ≤
          S V (fun y => one (Adj E x y) + one (u=x)*one (v=y) + one (v=x)*one (u=y)) := by
        apply S_mono
        intro y _
        by_cases ha : Adj ((u,v)::E) x y
        · simp only [one, if_pos ha]
          rcases ha with ha|ha
          · rcases List.mem_cons.mp ha with he|he
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; simp; omega
            · rw [if_pos (show Adj E x y from Or.inl he)];omega
          · rcases List.mem_cons.mp ha with he|he
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; simp
            · rw [if_pos (show Adj E x y from Or.inr he)];omega
        · simp [one,ha]
      rw [S_add,S_add,S_mul,S_mul,S_one nd,S_one nd] at h'
      unfold deg
      apply Nat.le_trans h'
      apply Nat.add_le_add
      · apply Nat.add_le_add_left
        simp [one]
        split <;> simp <;> split <;> decide
      · simp [one]
        split <;> simp <;> split <;> decide
    rw [S_add,S_add,S_one nd,S_one nd] at h
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    unfold one at h
    split at h <;> split at h <;> omega

def d (E : Edges) (n : Nat) (x : Node) := deg E (vert E n) x
theorem degree_two (hx : x ∈ vert E n) : 2 ≤ d E n x := by
  obtain ⟨c,hc,xmem⟩ := used hx
  obtain ⟨a,am,b,bm,ab,_,_,ua,ub⟩ := neighbors hc xmem
  apply S_two (simple E n) (incl hc a am) (incl hc b bm) ab
  · simp [one,ua]
  · simp [one,ub]

/-- A vertex of degree two cannot occur on a cycle without both of its neighbors. -/
theorem transmit (hc : Cycle E n c) (hx : x ∈ c) (hy : y ∈ vert E n)
    (hd : d E n x ≤ 2) (adj : Adj E x y) : y ∈ c := by
  obtain ⟨a,am,b,bm,ab,_,_,ua,ub⟩ := neighbors hc hx
  apply Classical.byContradiction
  intro hy'
  have ay : a ≠ y := fun eq => hy' (eq ▸ am)
  have by' : b ≠ y := fun eq => hy' (eq ▸ bm)
  have h : 3 ≤ d E n x := by
    apply S_three (simple E n) (incl hc a am) (incl hc b bm) hy ab ay by'
    · simp [one,ua]
    · simp [one,ub]
    · simp [one,adj]
  omega

theorem overlap (small : (vert E n).length < 2*n)
    {c' : List Node} (hc : Cycle E n c) (hk : Cycle E n c') :
    ∃ x ∈ c, x ∈ c' := by
  apply Classical.byContradiction
  intro nope
  have h : S (vert E n) (fun x => one (x ∈ c) + one (x ∈ c')) ≤
           S (vert E n) (fun _ => 1) := by
    apply S_mono
    intro x _
    by_cases hx : x ∈ c
    · have nx : x ∉ c' := fun ex => nope ⟨x,hx,ex⟩
      simp [one,hx,nx]
    · simp [one,hx]
      split <;> decide
  rw [S_add, size hc, size hk, S_const] at h
  omega

/-- If every vertex but b had degree two, a survivor avoiding b that
    meets the cycle would have to contain b as well. -/
theorem other_branch (stable : Stable E n) (small : (vert E n).length < 2*n)
    (hc : Cycle E n c) (hb : b ∈ c) : ∃ y ∈ c, y ≠ b ∧ 3 ≤ d E n y := by
  apply Classical.byContradiction
  intro no
  have low : ∀ y ∈ c, y ≠ b → d E n y ≤ 2 := by
    intro y hy ne
    have h : ¬3 ≤ d E n y := fun high => no ⟨y,hy,ne,high⟩
    omega
  obtain ⟨k,hk,nb⟩ := stable b
  obtain ⟨x,hx,kx⟩ := overlap small hc hk
  have xb : x ≠ b := fun e => nb (e ▸ kx)
  have all := spread hc hb (fun v => v ∈ k)
    (fun v hv vb w hw _ edge kv => transmit hk kv (incl hc w hw) (low v hv vb) edge)
    hx xb kx
  obtain ⟨a,ha,_,_,_,ba,_,ba',_⟩ := neighbors hc hb
  exact nb (transmit hk (all a ha (Ne.symm ba)) (incl hc b hb) (low a ha (Ne.symm ba)) (sym ba'))

def Forces (E : Edges) (n : Nat) (x b : Node) := ∀ c, Cycle E n c → x ∈ c → b ∈ c

/-- Each direction out of x encounters a branch. Rather than selecting paths,
    propagate "is forced by x" on the cycle with a single exception b. -/
theorem another_forced (stable : Stable E n) (small : (vert E n).length < 2*n)
    (hc : Cycle E n c) (hb : b ∈ c) (hx : x ∈ c) (xb : x ≠ b) :
    ∃ y ∈ c, y ≠ b ∧ 3 ≤ d E n y ∧ Forces E n x y := by
  apply Classical.byContradiction
  intro no
  have low : ∀ y ∈ c, y ≠ b → Forces E n x y → d E n y ≤ 2 := by
    intro y hy yb fy
    have h : ¬3 ≤ d E n y := fun high => no ⟨y,hy,yb,high,fy⟩
    omega
  have all := spread hc hb (Forces E n x)
    (fun v hv vb w hw _ edge fv k hk kx =>
      transmit hk (fv k hk kx) (incl hc w hw) (low v hv vb fv) edge)
    hx xb (fun _ _ h => h)
  obtain ⟨y,hy,yb,high⟩ := other_branch stable small hc hb
  have := low y hy yb (all y hy yb)
  omega

def branch (E : Edges) (n : Nat) (x : Node) := one (3 ≤ d E n x)
def charge (E : Edges) (n : Nat) (x b : Node) := branch E n b * one (Forces E n x b)

theorem row (stable : Stable E n) (small : (vert E n).length < 2*n)
    (hx : x ∈ vert E n) :
    2 ≤ branch E n x + S (vert E n) (charge E n x) := by
  by_cases high : 3 ≤ d E n x
  · have h : S (vert E n) (fun v => one (x=v)) ≤ S (vert E n) (charge E n x) := by
      apply S_mono
      intro v _
      by_cases he : x=v
      · subst v
        have self : Forces E n x x := fun _ _ h => h
        simp [one,charge,branch,high,self]
      · simp [one,he]
    rw [S_one (simple E n)] at h
    have hh : branch E n x = 1 := by simp [branch,one,high]
    have u : one (x ∈ vert E n) = 1 := by simp [one,hx]
    omega
  obtain ⟨c,hc,xc⟩ := used hx
  obtain ⟨a,ha,_,_,_,xa,_⟩ := neighbors hc xc
  obtain ⟨y,hy,_,dy,fy⟩ := another_forced stable small hc ha xc xa
  have xy : x ≠ y := fun eq => high (eq.symm ▸ dy)
  obtain ⟨z,hz,zy,dz,fz⟩ := another_forced stable small hc hy xc xy
  have h : 2 ≤ S (vert E n) (charge E n x) := by
    apply S_two (simple E n) (incl hc z hz) (incl hc y hy) zy
    · simp [charge,branch,one,dz,fz]
    · simp [charge,branch,one,dy,fy]
  omega

/-- Any branch b is forced by at most N−n vertices: a cycle avoiding b
    supplies n different vertices that cannot force it. -/
theorem column (stable : Stable E n) (b : Node) :
    S (vert E n) (fun x => charge E n x b) + n * branch E n b ≤
    (vert E n).length * branch E n b := by
  obtain ⟨c,hc,nb⟩ := stable b
  have h : S (vert E n) (fun x => one (Forces E n x b) + one (x ∈ c)) ≤
            S (vert E n) (fun _ => 1) := by
    apply S_mono
    intro x _
    by_cases hx : x ∈ c
    · have hf : ¬Forces E n x b := fun f => nb (f c hc hx)
      simp [one,hx,hf]
    · simp [one,hx]
      split <;> decide
  rw [S_add,size hc,S_const,Nat.one_mul] at h
  unfold charge
  rw [S_mul,Nat.mul_comm n,Nat.mul_comm (vert E n).length,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ h

theorem count (stable : Stable E n) (small : (vert E n).length < 2*n) :
    2*(vert E n).length + n*S (vert E n) (branch E n) ≤
    (vert E n).length * S (vert E n) (branch E n) + S (vert E n) (branch E n) := by
  have r : S (vert E n) (fun _ => 2) ≤
      S (vert E n) (fun x => branch E n x + S (vert E n) (charge E n x)) :=
    S_mono (fun _ hx => row stable small hx)
  rw [S_const,S_add,S_swap] at r
  have k : S (vert E n) (fun b => S (vert E n) (fun x => charge E n x b) +
      n * branch E n b) ≤
      S (vert E n) (fun b => (vert E n).length * branch E n b) :=
    S_mono (fun b _ => column stable b)
  rw [S_add,S_mul,S_mul] at k
  omega

theorem budget (E : Edges) (n : Nat) :
    2*(vert E n).length + S (vert E n) (branch E n) ≤ 2*E.length := by
  have h : S (vert E n) (fun x => 2 + branch E n x) ≤ S (vert E n) (d E n) := by
    apply S_mono
    intro x hx
    have low := degree_two hx
    unfold branch one
    split <;> omega
  rw [S_add,S_const] at h
  exact Nat.le_trans h (handshake E (simple E n))


theorem counting {k : Nat} (hk : 3 ≤ k) (hs : Ladder.Stable E k)
    (small : E.length < 2*k) :
    ∃ N B : Nat, k ≤ N ∧ 2*N+B ≤ 2*E.length ∧ 2*N+k*B ≤ N*B+B := by
  have stable : Stable E k := by
    intro x
    obtain ⟨c,len,nd,avoid,steps⟩ := hs x
    exact ⟨c,⟨len,nd,hk,steps⟩,avoid⟩
  have h := budget E k
  have short : (vert E k).length < 2*k := by omega
  obtain ⟨c,hc,_⟩ := stable (0,0)
  have lo : k ≤ (vert E k).length := by
    have h' : S (vert E k) (fun x => one (x ∈ c)) ≤ S (vert E k) (fun _ => 1) := by
      apply S_mono
      intro x _
      unfold one
      split <;> decide
    rw [size hc,S_const,Nat.one_mul] at h'
    exact h'
  exact ⟨_,_,lo,h,count stable short⟩

#print axioms counting
end
end LadderLower
