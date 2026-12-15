import Std
/-!
A finite simple graph is given by an ordered duplicate-free edge list.
The vertex set is its finite support (all endpoints).  We prove a stronger
quantifier over deleted vertices: it may be any pair of natural numbers.
Every displayed cycle is necessarily in the support, by its edge checks.
No assumption about optimality and no external theorem is used.
-/
namespace Ladder
abbrev V := Nat × Nat
abbrev Graph := List (V × V)
def Adj (E : Graph) (x y : V) : Prop := (x,y) ∈ E ∨ (y,x) ∈ E
def Strict (e : V × V) : Prop := e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)
def Simple (E : Graph) : Prop := E.Nodup ∧ ∀ e ∈ E, Strict e
def steps (c : List V) := c.zip (c.drop 1 ++ c.take 1)
def Stable (E : Graph) (n : Nat) : Prop :=
  ∀ x : V, ∃ c : List V, c.length = n ∧ c.Nodup ∧ x ∉ c ∧
      ∀ e ∈ steps c, Adj E e.1 e.2

-- Helper for disjoint concatenation.
theorem cleanAppend {α : Type} {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (sep : ∀ x, x ∈ a → x ∈ b → False) : (a ++ b).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  exact ⟨ha,hb,fun x hx y hy h => sep x hx (h ▸ hy)⟩

-- Paths list both endpoints; adjacent paths join across one further edge.
inductive Seg (E : Graph) : V → V → List V → Prop
| single (x : V) : Seg E x x [x]
| join {x y z t a b} : Seg E x y a → Seg E z t b → Adj E y z → Seg E x t (a ++ b)

variable {E F : Graph} {x y z t : V} {a b : List V}
theorem Seg.mono (h : Seg E x y a) (sub : ∀ e ∈ E, e ∈ F) : Seg F x y a := by
  induction h with
  | single => exact .single _
  | join _ _ edge ih ik => exact ih.join ik (edge.imp (sub _) (sub _))

theorem Seg.starts (h : Seg E x y a) : ∃ r, a = x::r := by
  induction h with
  | single => exact ⟨[],rfl⟩
  | join _ _ _ ih _ =>
    obtain ⟨q,hq⟩ := ih
    rw [hq,List.cons_append]
    exact ⟨_,rfl⟩

theorem Seg.follow (h : Seg E x y a) (w : V) (last : Adj E y w) :
    ∀ e ∈ a.zip (a.drop 1 ++ [w]), Adj E e.1 e.2 := by
  induction h generalizing w with
  | single x => simpa using last
  | @join x y z t a b left right edge ih ik =>
    have eq : (a ++ b).drop 1 ++ [w] = (a.drop 1 ++ [z]) ++ (b.drop 1 ++ [w]) := by
      obtain ⟨u,rfl⟩ := left.starts
      obtain ⟨v,rfl⟩ := right.starts
      simp
    have hl : a.length = (a.drop 1 ++ [z]).length := by
      obtain ⟨u,rfl⟩ := left.starts
      simp
    rw [eq,List.zip_append hl]
    intro e he
    exact (List.mem_append.mp he).elim (ih z edge e) (ik w last e)

theorem Seg.close (h : Seg E x y a) (last : Adj E y x) :
    ∀ e ∈ steps a, Adj E e.1 e.2 := by
  have eq : a.take 1 = [x] := by obtain ⟨q,rfl⟩ := h.starts; rfl
  unfold steps
  rw [eq]
  exact h.follow _ last

def Pack (E : Graph) (x y : V) (n : Nat) (P : V → Prop) : Prop :=
  ∃ c : List V, Seg E x y c ∧ c.Nodup ∧ c.length = n ∧ ∀ v ∈ c, P v

variable {P Q : V → Prop} {n k : Nat}
theorem Pack.join (u : Pack E x y n P) (v : Pack E z t k Q)
    (link : Adj E y z) (sep : ∀ r, P r → Q r → False) :
    Pack E x t (n+k) (fun r => P r ∨ Q r) := by
  obtain ⟨a,ha,na,la,pa⟩ := u
  obtain ⟨b,hb,nb,lb,pb⟩ := v
  refine ⟨a++b,ha.join hb link,cleanAppend na nb (fun r h g => sep r (pa r h) (pb r g)),
    by simp [la,lb],fun r hr => ?_⟩
  exact (List.mem_append.mp hr).imp (pa r) (pb r)

theorem Pack.cast (u : Pack E x y n P) (len : n = k) (imp : ∀ r, P r → Q r) :
    Pack E x y k Q := by
  obtain ⟨a,h,g,l,p⟩ := u
  exact ⟨a,h,g,l.trans len,fun r hr => imp r (p r hr)⟩

theorem Pack.mono (u : Pack E x y n P) (sub : ∀ e ∈ E, e ∈ F) :
    Pack F x y n P := by
  obtain ⟨a,h,g,l,p⟩ := u
  exact ⟨a,h.mono sub,g,l,p⟩

theorem unitPack (E : Graph) (v : V) : Pack E v v 1 (fun w => w = v) :=
  ⟨[v],.single v,by simp,rfl,by simp⟩

-- A row carries p+1 vertices. False denotes its first terminal.
def pt (p i : Nat) (s : Bool) : V := (i, if s then p else 0)
def row (p i : Nat) : Graph := (List.range p).map (fun j => ((i,j),(i,j+1)))

theorem row_mem {e : V × V} {p i : Nat} :
    e ∈ row p i ↔ ∃ j < p, ((i,j),(i,j+1)) = e := by
  simp [row]

theorem row_pack (p i : Nat) (s : Bool) :
    Pack (row p i) (pt p i s) (pt p i (!s)) (p+1) (fun v => v.1 = i ∧ v.2 ≤ p) := by
  induction p with
  | zero =>
    cases s <;> apply (unitPack _ (i,0)).cast rfl <;> simp
  | succ p ih =>
    have sub : ∀ e ∈ row p i, e ∈ row (p+1) i := by
      intro e h
      obtain ⟨j,hj,rfl⟩ := row_mem.mp h
      exact row_mem.mpr ⟨j,by omega,rfl⟩
    have edge : ((i,p),(i,p+1)) ∈ row (p+1) i := row_mem.mpr ⟨p,by omega,rfl⟩
    have u := ih.mono sub
    have v := unitPack (row (p+1) i) (i,p+1)
    cases s
    · have h := u.join v (Or.inl edge) (by rintro r hr rfl; simp at hr; omega)
      apply h.cast rfl
      rintro r (⟨hi,hj⟩|rfl)
      · exact ⟨hi,by omega⟩
      · simp
    · have h := v.join u (Or.inr edge) (by rintro r rfl hr; simp at hr; omega)
      apply h.cast (by omega)
      rintro r (rfl|⟨hi,hj⟩)
      · simp
      · exact ⟨hi,by omega⟩


theorem line {p i : Nat} (s : Bool) (sub : ∀ e ∈ row p i, e ∈ E) :
    Pack E (pt p i s) (pt p i (!s)) (p+1) (fun v => v.1 = i) :=
  ((row_pack p i s).mono sub).cast rfl fun _ h => h.1

theorem rowSimple (p i : Nat) : Simple (row p i) := by
  constructor
  · unfold row List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_range (n := p)).imp fun h e => h (by simpa using e)
  · intro e he
    obtain ⟨j,_,rfl⟩ := row_mem.mp he
    exact .inr ⟨rfl,Nat.lt_succ_self _⟩

theorem Simple.cat (h : Simple E) (g : Simple F)
    (sep : ∀ e, e ∈ E → e ∈ F → False) : Simple (E++F) :=
  ⟨cleanAppend h.1 g.1 sep, fun e he => (List.mem_append.mp he).elim (h.2 e) (g.2 e)⟩

theorem Simple.addRow (h : Simple E) (p i : Nat)
    (fresh : ∀ e ∈ E, e.1.1 = i → e.2.1 = i → False) : Simple (E++row p i) := by
  apply h.cat (rowSimple p i)
  intro e he hf
  obtain ⟨j,_,rfl⟩ := row_mem.mp hf
  exact fresh _ he rfl rfl

-- Core numbering: rows 0=(0,3), 1=(1,5), 2=(2), 3=(4), 4=(6,9), 5=(7,8).
-- Each of the four paired rows is stretched to p+1 vertices.
def links (p : Nat) : Graph :=
  [((0,0),(1,0)), ((0,0),(2,0)), ((1,0),(3,0)), ((2,0),(3,0)),
   ((2,0),(4,0)), ((0,p),(1,p)), ((0,p),(5,0)), ((3,0),(5,p)), ((1,p),(4,p))]
def base (p : Nat) : Graph := links p ++ row p 0 ++ row p 1 ++ row p 4 ++ row p 5

theorem in_base {p i : Nat} (h : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) :
    ∀ e ∈ row p i, e ∈ base p := by
  intro e he
  simp only [base,List.mem_append]
  rcases h with rfl|rfl|rfl|rfl <;> simp [he]

def OpenCore (E : Graph) (r : Nat) := Simple E ∧
  ∀ e ∈ E, e.2.1 ≤ r ∧ ¬(e.1.1 = 4 ∧ e.2.1 = r)

theorem base_open (p : Nat) (hp : 0 < p) : OpenCore (base p) 5 := by
  have ne : p ≠ 0 := by omega
  have hl : Simple (links p) := by
    constructor
    · simp [links,ne,Ne.symm ne]
    · simp [links,Strict]
  have shape : ∀ e ∈ links p, e.1.1 < e.2.1 := by simp [links]
  constructor
  · unfold base
    apply Simple.addRow
    · apply Simple.addRow
      · apply Simple.addRow
        · apply hl.addRow
          intro e he u v
          have := shape _ he
          omega
        · intro e he u v
          simp only [List.mem_append,row_mem] at he
          rcases he with h|⟨_,_,rfl⟩
          · have := shape _ h; omega
          · contradiction
      · intro e he u v
        simp only [List.mem_append,row_mem] at he
        rcases he with (h|⟨_,_,rfl⟩)|⟨_,_,rfl⟩
        · have := shape _ h; omega
        all_goals simp at u
    · intro e he u v
      simp only [List.mem_append,row_mem] at he
      rcases he with ((h|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩
      · have := shape _ h; omega
      all_goals simp at u
  · intro e he
    simp only [base,List.mem_append,row_mem] at he
    rcases he with (((h|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩
    · simp [links] at h
      rcases h with h|h|h|h|h|h|h|h|h <;> subst e <;> simp
    all_goals simp


theorem joinsCore {p : Nat} {u v : V} (h : Adj (links p) u v) :
    Adj (base p) u v := by
  have sub : ∀ e ∈ links p, e ∈ base p := by
    intro e he
    simp [base,he]
  exact h.imp (sub _) (sub _)

/-- The two paths we need before the closing edges are put back.
Ordinary paths always avoid the requested vertex.  Crossed paths are
longer by p, enough to absorb a skipped row in the inductive step. -/
def Ordinary (E : Graph) (p r n : Nat) (x : V) :=
  ∃ s : Bool, Pack E (pt p 4 s) (pt p r s) n (fun v => v.1 ≤ r ∧ v ≠ x)
def Crossed (E : Graph) (p r n : Nat) (s : Bool) :=
  Pack E (pt p 4 s) (pt p r (!s)) (n+p) (fun v => v.1 ≤ r)

-- The twelve explicit paths in the ten-vertex template.  'line' traverses
-- an entire stretched marked edge and 'unitPack' visits one vertex.
set_option maxHeartbeats 800000

theorem cell (E : Graph) (i j : Nat) :
    Pack E (i,j) (i,j) 1 (fun v => v.1 = i ∧ v.2 = j) :=
  (unitPack E (i,j)).cast rfl (by rintro _ rfl; simp)
-- 9 6 2 4 1 5 3 7 8
theorem template0 (p : Nat) (_hp : 0 < p) (x : V) (hx : x.1 > 5 ∨ (x.1 = 0 ∧ x.2 ≠ p)) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨true,?_⟩
  have h0 := (line (p := p) (i := 4) true (in_base (by decide)))
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (line (p := p) (i := 1) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 0 p)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 9 5 3 0 2 4 8 7
theorem template1 (p : Nat) (_hp : 0 < p) (x : V) (hx : x.1 = 1 ∧ x.2 ≠ p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨false,?_⟩
  have h0 := (line (p := p) (i := 4) false (in_base (by decide)))
  have h1 := h0.join (cell (base p) 1 p)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (line (p := p) (i := 0) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 9 5 3 0 1 4 8 7
theorem template2 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 2) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨false,?_⟩
  have h0 := (line (p := p) (i := 4) false (in_base (by decide)))
  have h1 := h0.join (cell (base p) 1 p)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (line (p := p) (i := 0) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 1 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 9 5 1 0 2 4 8 7
theorem template3 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 0 ∧ x.2 = p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨false,?_⟩
  have h0 := (line (p := p) (i := 4) false (in_base (by decide)))
  have h1 := h0.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 0 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 9 6 2 0 1 5 3 7 8
theorem template4 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 3) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨true,?_⟩
  have h0 := (line (p := p) (i := 4) true (in_base (by decide)))
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 0 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (line (p := p) (i := 1) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 0 p)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 9 6 2 4 1 0 3 7 8
theorem template5 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 1 ∧ x.2 = p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨true,?_⟩
  have h0 := (line (p := p) (i := 4) true (in_base (by decide)))
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 1 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 9 5 1 4 2 0 3 7 8
theorem template6 (p : Nat) (_hp : 0 < p) (x : V) (hx : x.1 = 4 ∧ x.2 ≠ p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨true,?_⟩
  have h0 := (cell (base p) 4 p)
  have h1 := h0.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 9 6 2 0 3 5 1 4 8
theorem template7 (p : Nat) (_hp : 0 < p) (x : V) (hx : x.1 = 5 ∧ x.2 ≠ p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨true,?_⟩
  have h0 := (line (p := p) (i := 4) true (in_base (by decide)))
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (cell (base p) 5 p)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 9 5 1 4 2 0 3 7
theorem template8 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 5 ∧ x.2 = p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨false,?_⟩
  have h0 := (line (p := p) (i := 4) false (in_base (by decide)))
  have h1 := h0.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (cell (base p) 5 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 2 0 3 5 1 4 8 7
theorem template9 (p : Nat) (hp : 0 < p) (x : V) (hx : x.1 = 4 ∧ x.2 = p) :
    Ordinary (base p) p 5 (3*(p+1)+3) x := by
  refine ⟨false,?_⟩
  have h0 := (cell (base p) 4 0)
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  constructor
  · omega
  · intro he; subst x; omega

-- 6 9 5 1 4 2 0 3 7 8
theorem template10 (p : Nat) (_hp : 0 < p)  :
    Crossed (base p) p 5 (3*(p+1)+3) false := by
  unfold Crossed
  have h0 := (line (p := p) (i := 4) false (in_base (by decide)))
  have h1 := h0.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  omega

-- 9 6 2 0 3 5 1 4 8 7
theorem template11 (p : Nat) (_hp : 0 < p)  :
    Crossed (base p) p 5 (3*(p+1)+3) true := by
  unfold Crossed
  have h0 := (line (p := p) (i := 4) true (in_base (by decide)))
  have h1 := h0.join (cell (base p) 2 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h2 := h1.join (line (p := p) (i := 0) false (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h3 := h2.join (line (p := p) (i := 1) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h4 := h3.join (cell (base p) 3 0)
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  have h5 := h4.join (line (p := p) (i := 5) true (in_base (by decide)))
    (joinsCore (by simp [Adj,links,pt])) (by intro v u g; omega)
  apply h5.cast (by omega)
  intro v hv
  omega


theorem base_paths (p : Nat) (hp : 0 < p) :
    (∀ x : V, Ordinary (base p) p 5 (3*(p+1)+3) x) ∧
    (∀ s : Bool, Crossed (base p) p 5 (3*(p+1)+3) s) := by
  constructor
  · intro x
    by_cases h : x.1 > 5
    · exact template0 p hp x (.inl h)
    have hw : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
    rcases hw with f|f|f|f|f|f
    · by_cases g : x.2 = p
      · exact template3 p hp x ⟨f,g⟩
      · exact template0 p hp x (.inr ⟨f,g⟩)
    · by_cases g : x.2 = p
      · exact template5 p hp x ⟨f,g⟩
      · exact template1 p hp x ⟨f,g⟩
    · exact template2 p hp x f
    · exact template4 p hp x f
    · by_cases g : x.2 = p
      · exact template9 p hp x ⟨f,g⟩
      · exact template6 p hp x ⟨f,g⟩
    · by_cases g : x.2 = p
      · exact template8 p hp x ⟨f,g⟩
      · exact template7 p hp x ⟨f,g⟩
  · intro s
    cases s
    · exact template10 p hp
    · exact template11 p hp

-- Flip the local numbering in each added row: an ordinary traversal
-- ends at the same Boolean label, without an explicit parity split.
def rails (p r : Nat) : Graph :=
  [((r,0),(r+1,p)),((r,p),(r+1,0))]
def extend (E : Graph) (p r : Nat) := E ++ rails p r ++ row p (r+1)
def finish (E : Graph) (p r : Nat) : Graph := E ++ [((4,0),(r,0)),((4,p),(r,p))]

theorem growOpen {r p : Nat} (hr : 5 ≤ r) (hp : 0 < p) (old : OpenCore E r) :
    OpenCore (extend E p r) (r+1) := by
  have sr : Simple (rails p r) := by
    have n : 0 ≠ p := by omega
    constructor
    · simp [rails,n]
    · simp [rails,Strict]
  constructor
  · unfold extend
    apply Simple.addRow
    · apply old.1.cat sr
      intro e he hf
      have := (old.2 _ he).1
      simp [rails] at hf
      rcases hf with rfl|rfl <;> simp at this <;> omega
    · intro e he a b
      rcases List.mem_append.mp he with he|he
      · have := (old.2 _ he).1; omega
      · simp [rails] at he
        rcases he with rfl|rfl <;> simp at a
  · intro e he
    simp only [extend,List.mem_append,row_mem] at he
    rcases he with (he|he)|⟨_,_,rfl⟩
    · have := (old.2 _ he).1; omega
    · simp [rails] at he
      rcases he with rfl|rfl <;> simp <;> omega
    · simp; omega

theorem finishSimple {r p : Nat} (hr : 5 ≤ r) (hp : 0 < p) (old : OpenCore E r) :
    Simple (finish E p r) := by
  apply old.1.cat
  · have n : 0 ≠ p := by omega
    have l : 4 < r := by omega
    constructor
    · simp [n]
    · simp [Strict,l]
  · intro e he hf
    have u := (old.2 _ he).2
    simp at hf
    rcases hf with rfl|rfl <;> exact u ⟨rfl,rfl⟩

theorem rail (E : Graph) (p r : Nat) (s : Bool) :
    Adj (extend E p r) (pt p r s) (pt p (r+1) (!s)) := by
  cases s <;> simp [Adj,extend,rails,pt]

theorem keep (E : Graph) (p r : Nat) :
    ∀ e ∈ E, e ∈ extend E p r := by
  intro e h; simp [extend,h]

theorem newLine (E : Graph) (p r : Nat) (s : Bool) :
    Pack (extend E p r) (pt p (r+1) (!s)) (pt p (r+1) s) (p+1)
      (fun v => v.1 = r+1) := by
  have u := line (p := p) (i := r+1) (!s) (E := extend E p r)
    (by intro e h; simp [extend,h])
  simpa using u

theorem growCrossed {p r n : Nat} (s : Bool) (h : Crossed E p r n s) :
    Crossed (extend E p r) p (r+1) (n+(p+1)) s := by
  unfold Crossed at *
  have u := (h.mono (keep E p r)).join (newLine E p r (!s)) (rail E p r (!s))
    (by intro v u g; omega)
  exact u.cast (by omega) (by intro v u; omega)

theorem growOrdinary {p r n : Nat} (hp : 0 < p)
    (A : ∀ x, Ordinary E p r n x) (B : ∀ s, Crossed E p r n s) (x : V) :
    Ordinary (extend E p r) p (r+1) (n+(p+1)) x := by
  by_cases d : x.1 = r+1
  · -- Skip the fresh row except for one surviving endpoint.
    have ok : ∃ s : Bool, pt p (r+1) s ≠ x := by
      by_cases h : pt p (r+1) false = x
      · refine ⟨true,?_⟩
        rw [←h]
        simp [pt,Nat.ne_of_gt hp]
      · exact ⟨false,h⟩
    obtain ⟨s,hs⟩ := ok
    have link := rail E p r (!s)
    rw [Bool.not_not] at link
    have h := B s
    unfold Crossed at h
    have u := (h.mono (keep E p r)).join (unitPack _ (pt p (r+1) s)) link
      (by rintro v hv rfl; simp [pt] at hv; omega)
    refine ⟨s, u.cast (by omega) ?_⟩
    rintro v (hv|rfl)
    · exact ⟨by omega,by intro h; subst x; omega⟩
    · exact ⟨Nat.le_refl _,hs⟩
  · -- The deleted vertex is outside the fresh row, traverse it all.
    obtain ⟨s,h⟩ := A x
    have u := (h.mono (keep E p r)).join (newLine E p r s) (rail E p r s)
      (by intro v hv h; omega)
    refine ⟨s, u.cast rfl ?_⟩
    rintro v (⟨hv,hx⟩|hv)
    · exact ⟨by omega,hx⟩
    · exact ⟨by omega,by intro h; subst x; omega⟩


def core (p : Nat) : Nat → Graph
| 0 => base p
| m+1 => extend (core p m) p (m+5)

theorem inductive_paths (p : Nat) (hp : 0 < p) (m : Nat) :
    OpenCore (core p m) (m+5) ∧
    (∀ x, Ordinary (core p m) p (m+5) ((m+3)*(p+1)+3) x) ∧
    (∀ s, Crossed (core p m) p (m+5) ((m+3)*(p+1)+3) s) := by
  induction m with
  | zero => exact ⟨base_open p hp,base_paths p hp⟩
  | succ m ih =>
    change OpenCore (extend (core p m) p (m+5)) (m+5+1) ∧
      (∀ x, Ordinary (extend (core p m) p (m+5)) p (m+5+1) ((m+3+1)*(p+1)+3) x) ∧
      (∀ s, Crossed (extend (core p m) p (m+5)) p (m+5+1) ((m+3+1)*(p+1)+3) s)
    have fix : (m+3+1)*(p+1)+3 = ((m+3)*(p+1)+3)+(p+1) := by
      rw [Nat.succ_mul]; omega
    rw [fix]
    exact ⟨growOpen (by omega) hp ih.1, growOrdinary hp ih.2.1 ih.2.2,
      fun s => growCrossed s (ih.2.2 s)⟩

theorem core_length (p m : Nat) :
    (core p m).length = (m+3)*(p+1)+3 + (m+3) + (p+1) - 1 := by
  induction m with
  | zero => simp [core,base,links,row]; omega
  | succ m ih =>
    change (extend (core p m) p (m+5)).length = (m+3+1)*(p+1)+3 + (m+3+1)+(p+1)-1
    simp only [extend,List.length_append,ih,rails,row,List.length_map,List.length_range,
      List.length_cons,List.length_nil,Nat.succ_mul]
    omega

theorem stableFinish {p r n : Nat} (h : ∀ x, Ordinary E p r n x) :
    Stable (finish E p r) n := by
  intro x
  obtain ⟨s,c,seg,nd,len,good⟩ := h x
  have use : ∀ e ∈ E, e ∈ finish E p r := by intro e he; simp [finish,he]
  have link : Adj (finish E p r) (pt p r s) (pt p 4 s) := by
    cases s <;> simp [Adj,finish,pt]
  exact ⟨c,len,nd,fun inside => (good x inside).2 rfl,(seg.mono use).close link⟩

/-- Concrete universal ladder construction. p+1 is the number of vertices
of each long row and m is the number of inserted columns. -/
theorem ladder (m p : Nat) (hp : 0 < p) :
    let E := finish (core p m) p (m+5)
    Simple E ∧ E.length = ((m+3)*(p+1)+3) + (m+3) + (p+1) + 1 ∧
    Stable E ((m+3)*(p+1)+3) := by
  have h := inductive_paths p hp m
  refine ⟨finishSimple (by omega) hp h.1,?_,stableFinish h.2.1⟩
  simp only [finish,List.length_append,core_length,List.length_cons,List.length_nil]
  omega

/-- For any a ≥ 3 and b ≥ 2 a simple graph on finite support with
n + a + b + 1 edges has a simple n-cycle after deletion of any vertex,
where n = ab + 3. No near-square condition is needed for this upper bound. -/
theorem universal (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b) :
    ∃ E : Graph, Simple E ∧ E.length = (a*b+3) + a + b + 1 ∧ Stable E (a*b+3) := by
  have h := ladder (a-3) (b-1) (by omega)
  dsimp only at h
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel (show 1 ≤ b by omega)] at h
  exact ⟨_,h⟩

#print axioms universal
#print axioms ladder
end Ladder


namespace Ladder

/-- Vertex membership means occurrence at an endpoint. The list may repeat
an endpoint, but its support is a finite set. -/
def support (E : Graph) : List V := E.map Prod.fst ++ E.map Prod.snd

theorem cycle_in_support (E : Graph) (c : List V)
    (h : ∀ e ∈ steps c, Adj E e.1 e.2) (x : V) (hx : x ∈ c) : x ∈ support E := by
  have eq : (steps c).map Prod.fst = c := by
    apply List.map_fst_zip
    simp; omega
  rw [←eq] at hx
  obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp hx
  unfold support
  rw [List.mem_append]
  rcases h _ he with h|h
  · exact .inl (List.mem_map_of_mem (f := Prod.fst) h)
  · exact .inr (List.mem_map_of_mem (f := Prod.snd) h)

theorem finite_certificate (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b) :
    ∃ E : Graph, Simple E ∧ E.length = (a*b+3)+a+b+1 ∧
      support E ≠ [] ∧ ∀ x ∈ support E, ∃ c : List V,
        c.length = a*b+3 ∧ c.Nodup ∧ x ∉ c ∧
        (∀ y ∈ c, y ∈ support E) ∧ (∀ e ∈ steps c, Adj E e.1 e.2) := by
  obtain ⟨E,hE,hL,h⟩ := universal a b ha hb
  refine ⟨E,hE,hL,?_,?_⟩
  · intro empty
    have u := congrArg List.length empty
    simp [support,hL] at u
  · intro x _
    obtain ⟨c,len,nd,hx,ht⟩ := h x
    exact ⟨c,len,nd,hx,cycle_in_support E c ht,ht⟩

/-- A natural-number characterization of ceil(2 sqrt(n−1)) when n=ab+3.
Writing d=a+b+1, we show (d−1)² < 4(n−1) ≤ d². -/
theorem near_square (a b : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ b+2) (hba : b ≤ a+2) :
    (a+b)*(a+b) < 4*(a*b+2) ∧ 4*(a*b+2) ≤ (a+b+1)*(a+b+1) := by
  have cases : a = b ∨ a = b+1 ∨ a = b+2 ∨ b = a+1 ∨ b = a+2 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

theorem matching_numeric_lower (a b e : Nat) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ b+2) (hba : b ≤ a+2)
    (bound : 4*(a*b+2) ≤ (e-(a*b+3))*(e-(a*b+3))) :
    (a*b+3)+a+b+1 ≤ e := by
  have h := (near_square a b ha hb hab hba).1
  apply Classical.byContradiction
  intro high
  have q : e-(a*b+3) ≤ a+b := by omega
  have bad := Nat.mul_le_mul q q
  omega

#print axioms finite_certificate
#print axioms near_square
#print axioms matching_numeric_lower
end Ladder

