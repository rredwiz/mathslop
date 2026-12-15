import Std

/-!
Finite necessary-condition checker for OEIS A365236(10), using only Std.
SweepAll.lean proves rejection by this checker for every eligible dimension
and pair of extras (0 denotes an absent extra). Sound.lean and Geometry.lean
prove that every eligible tiling would have passed this checker.

State encoding:
* h is remaining height; due stores losses of row width in base 128,
  low digit first. For width <= 80 the digits cannot carry. A length s
  placed now consumes s of the gap and ends s rows in the future.
* p is the subset-sum generating polynomial of all unused tile lengths
  evaluated at 8192. q is the same for the current eligible list xs.
  Each coefficient counts subsets; at most 12 sides => <= 4096 subsets.
  Hence a zero base-8192 digit at the desired gap rules out the branch.
* ys lists lengths skipped on this row but still available on later rows.
* The recursion takes one step per row, plus at most d choices/skips
  per nonempty start event, of which there are at most d for d tiles.
-/
namespace TenProjection
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def factor (s : Nat) := (1 <<< (13*s)) + 1
def polynomial (xs : List Nat) := xs.foldl (fun c s => c * factor s) 1

def solve : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | f+1, h, due, p, q, xs, ys =>
    if h == 0 then p == 1 else
    let gap := due % 128
    if gap == 0 then solve f (h-1) (due >>> 7) p p (ys ++ xs) [] else
    if (q >>> (13*gap)) % 8192 == 0 then false else
    match xs with
    | [] => false
    | s::t =>
      let k := factor s
      let r := q/k
      solve f h due p r t (s::ys) ||
      (s <= gap && s <= h && solve f h (due - s + (s <<< (7*s))) (p/k) r t ys)

def sweep (xs : List Nat) (w h : Nat) :=
  let p := polynomial xs
  solve (h+xs.length*xs.length+1) h w p p xs []

def sizes (a b : Nat) := ([b,a].filter (· > 0)) ++ [10,9,8,7,6,5,4,3,2,1]
def passes (a b w : Nat) :=
  let area := 385+a*a+b*b
  w >= 10 && w >= b && w*w <= area && area%w == 0 &&
    sweep (sizes a b) w (area/w)


def below (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i r => f i && r) n

def fixed (a b : Nat) : Bool := (List.range 81).all fun w => !(passes a b w)
def testA (a : Nat) : Bool :=
  (List.range 56).all fun b => decide (b < a) || fixed a b

theorem idx56 : ∀ i : Fin 56, (List.range 56)[i.val]? = some i.val := by decide +kernel
theorem idx81 : ∀ i : Fin 81, (List.range 81)[i.val]? = some i.val := by decide +kernel

theorem both {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem useAt {f : Nat → Bool} {xs : List Nat} {j : Nat} (h : xs.all f = true)
    (i : Nat) (e : xs[i]? = some j) : f j = true := by
  induction xs generalizing i with
  | nil => cases i <;> cases e
  | cons a t ih =>
    have ht : (f a && t.all f) = true := h
    cases i with
    | zero => change some a = some j at e; cases e; exact (both ht).1
    | succ i => exact ih (both ht).2 i e

theorem notTrue {x : Bool} (h : (!x) = true) : x = false := by
  cases x <;> first | rfl | cases h

theorem useBelow {n : Nat} {f : Nat → Bool} (p : below n f = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim ((Nat.not_lt_zero i) hi)
  | succ n ih =>
    have hl : (f n && below n f) = true := p
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl h => exact ih (both hl).2 h
    | inr h => rw [h]; exact (both hl).1

theorem addRow (n : Nat) (head : testA n = true) (tail : below n testA = true) :
    below (n+1) testA = true := by
  change (testA n && below n testA) = true
  rw [head,tail]
  rfl

theorem reduce (allChecked : below 56 testA = true) (a b w : Nat)
    (hab : a ≤ b) (hb : b ≤ 55)
    (hw1 : 10 ≤ w) (hw2 : b ≤ w)
    (hw3 : w*w ≤ 385 + a*a + b*b)
    (hw4 : (385 + a*a + b*b) % w = 0) :
    sweep (sizes a b) w ((385+a*a+b*b)/w) = false := by
  have ha := Nat.le_trans hab hb
  have hw : w < 81 := by
    apply Nat.lt_of_not_ge
    intro bad
    have hh := Nat.add_le_add
      (Nat.add_le_add (Nat.le_refl 385) (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul hb hb)
    exact (by decide : ¬ (81*81 ≤ 385+55*55+55*55))
      (Nat.le_trans (Nat.mul_le_mul bad bad) (Nat.le_trans hw3 hh))
  have hrow := useBelow allChecked a (Nat.lt_succ_of_le ha)
  unfold testA at hrow
  have hp := useAt hrow b (idx56 ⟨b,Nat.lt_succ_of_le hb⟩)
  change (decide (b < a) || fixed a b) = true at hp
  rw [decide_eq_false (Nat.not_lt_of_ge hab)] at hp
  have hp' : fixed a b = true := hp
  unfold fixed at hp'
  have ht := useAt hp' w (idx81 ⟨w,hw⟩)
  change (!(passes a b w)) = true at ht
  have hz := notTrue ht
  unfold passes at hz
  dsimp only at hz
  rw [decide_eq_true hw1,decide_eq_true hw2,decide_eq_true hw3,hw4] at hz
  exact hz

#print axioms reduce

end TenProjection
