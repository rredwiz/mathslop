import TypeIIDescent

/-! An exact obstruction test for the Type II slice t*h = 6.
No primality or squarefreeness hypothesis is used. -/
namespace Factor24
open TypeIIDescent

def Hit (D r : Nat) : Prop := ∃ u, u ∣ D ∧ u % 24 = r

def Block (D : Nat) : Prop :=
  (¬ Hit D 13 ∧ ¬ Hit D 17 ∧ ¬ Hit D 19 ∧ ¬ Hit D 23) ∨
  (¬ Hit D 7 ∧ ¬ Hit D 11 ∧ ¬ Hit D 19 ∧ ¬ Hit D 23) ∨
  (¬ Hit D 5 ∧ ¬ Hit D 11 ∧ ¬ Hit D 17 ∧ ¬ Hit D 23) ∨
  (¬ Hit D 5 ∧ ¬ Hit D 7 ∧ ¬ Hit D 13 ∧ ¬ Hit D 23)

set_option maxHeartbeats 1000000 in
private theorem sq : ∀ a b : Fin 24, a.val*b.val%24 = 1 → a.val*a.val%24 = 1 :=
  by decide +kernel

theorem closed {D r s : Nat} (hd : D%24 = 1)
    (hr : Hit D r) (hs : Hit D s) : Hit D (r*s%24) := by
  obtain ⟨u,hu,rfl⟩ := hr
  obtain ⟨v,hv,rfl⟩ := hs
  have hl := Nat.lcm_dvd hu hv
  have hg : Nat.gcd u v ∣ Nat.lcm u v :=
    Nat.dvd_trans (Nat.gcd_dvd_left u v) (Nat.dvd_lcm_left u v)
  obtain ⟨x,hx⟩ := hg
  have hgD := Nat.dvd_trans (Nat.gcd_dvd_left u v) hu
  obtain ⟨b,hb⟩ := hgD
  have g2 : Nat.gcd u v * Nat.gcd u v % 24 = 1 := by
    rw [Nat.mul_mod]
    apply sq ⟨Nat.gcd u v % 24, Nat.mod_lt _ (by decide)⟩ ⟨b%24,Nat.mod_lt _ (by decide)⟩
    rw [hb,Nat.mul_mod] at hd
    exact hd
  refine ⟨x, Nat.dvd_trans ?_ hl, ?_⟩
  · rw [hx]
    exact Nat.dvd_mul_left _ _
  · rw [← Nat.mul_mod, ← Nat.gcd_mul_lcm, hx, ← Nat.mul_assoc,
        Nat.mul_mod, g2, Nat.one_mul, Nat.mod_mod]

theorem obstruction {D : Nat} (hd : D%24 = 1) :
    ¬ Hit D 23 ↔ Block D := by
  constructor
  · intro no
    have a : Hit D 5 → Hit D 19 → False := fun h j => no (closed hd h j)
    have b : Hit D 7 → Hit D 17 → False := fun h j => no (closed hd h j)
    have c : Hit D 11 → Hit D 13 → False := fun h j => no (closed hd h j)
    have d : Hit D 5 → Hit D 7 → Hit D 13 → False := fun h j k => no (closed hd (closed hd h j) k)
    have e : Hit D 5 → Hit D 11 → Hit D 17 → False := fun h j k => no (closed hd (closed hd h j) k)
    have f : Hit D 7 → Hit D 11 → Hit D 19 → False := fun h j k => no (closed hd (closed hd h j) k)
    have g : Hit D 13 → Hit D 17 → Hit D 19 → False := fun h j k => no (closed hd (closed hd h j) k)
    unfold Block
    grind
  · unfold Block
    grind
end Factor24

namespace Factor24
open TypeIIDescent

def Prime (q : Nat) : Prop :=
  1 < q ∧ ¬∃ a b, 1 < a ∧ 1 < b ∧ q = a*b

abbrev Plane (a b c r : Nat) : Prop := r=1 ∨ r=a ∨ r=b ∨ r=c

def Bad (D a b c : Nat) : Prop :=
  ∀ q, Prime q → q ∣ D → Plane a b c (q%24)

def BadFactorization (D : Nat) : Prop :=
  Bad D 5 7 11 ∨ Bad D 5 13 17 ∨ Bad D 7 13 19 ∨ Bad D 11 17 19

theorem allDiv {D a b c : Nat} (hd : D%24=1) (hb : Bad D a b c)
    (hm : ∀ x y, Plane a b c x → Plane a b c y → Plane a b c (x*y%24)) :
    ∀ u, u ∣ D → Plane a b c (u%24) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind n ih =>
    intro h
    have hn : n ≠ 0 := by
      intro eq
      rw [eq, Nat.zero_dvd] at h
      omega
    by_cases h1 : n = 1
    · rw [h1]
      exact Or.inl rfl
    by_cases hf : ∃ x y, 1 < x ∧ 1 < y ∧ n=x*y
    · obtain ⟨x,y,hx,hy,e⟩ := hf
      have xlt := Nat.mul_lt_mul_of_pos_right hy (show 0<x by omega)
      have ylt := Nat.mul_lt_mul_of_pos_right hx (show 0<y by omega)
      rw [Nat.one_mul,Nat.mul_comm y x,← e] at xlt
      rw [Nat.one_mul,← e] at ylt
      rw [e] at h ⊢
      rw [Nat.mul_mod]
      exact hm _ _ (ih x xlt (Nat.dvd_trans (Nat.dvd_mul_right _ _) h))
        (ih y ylt (Nat.dvd_trans (Nat.dvd_mul_left _ _) h))
    · exact hb n ⟨by omega,hf⟩ h

private theorem classes {q D : Nat} (hd : D%24=1) (hq : q ∣ D) :
    q%24=1 ∨ q%24=5 ∨ q%24=7 ∨ q%24=11 ∨ q%24=13 ∨ q%24=17 ∨ q%24=19 ∨ q%24=23 := by
  obtain ⟨b,hb⟩ := hq
  rw [hb,Nat.mul_mod] at hd
  have g2 : q%24*(q%24)%24=1 :=
    sq ⟨q%24,Nat.mod_lt _ (by decide)⟩ ⟨b%24,Nat.mod_lt _ (by decide)⟩ hd
  have table : ∀ x : Fin 24, x.val*x.val%24=1 →
      x.val=1 ∨ x.val=5 ∨ x.val=7 ∨ x.val=11 ∨ x.val=13 ∨ x.val=17 ∨ x.val=19 ∨ x.val=23 :=
    by decide +kernel
  exact table ⟨_,Nat.mod_lt _ (by decide)⟩ g2

theorem exactTest {D : Nat} (hd : D%24=1) :
    ¬ Hit D 23 ↔ BadFactorization D := by
  constructor
  · intro no
    have bl := (obstruction hd).mp no
    have hit : ∀ q, q∣D → Hit D (q%24) := fun q h => ⟨q,h,rfl⟩
    rcases bl with h|h|h|h
    · left; intro q _ hq; have := classes hd hq; have hr := hit q hq; unfold Plane; grind
    · right; left; intro q _ hq; have := classes hd hq; have hr := hit q hq; unfold Plane; grind
    · right; right; left; intro q _ hq; have := classes hd hq; have hr := hit q hq; unfold Plane; grind
    · right; right; right; intro q _ hq; have := classes hd hq; have hr := hit q hq; unfold Plane; grind
  · rintro (h|h|h|h) ⟨u,hu,he⟩
    all_goals
      have hh := allDiv hd h (by
        rintro x y (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;> decide) u hu
      rw [he] at hh
      exact (by decide : ¬ Plane _ _ _ 23) hh
end Factor24

namespace Factor24
open TypeIIDescent

/-- Exact criterion for an arbitrary Type II slice with t*h = 6. -/
theorem slice {p t h : Nat} (hs : t*h=6) :
    (∃ R, 4*t*h ∣ R+1 ∧ R ∣ (4*t*h)*(p*t)+1) ↔
      ¬ BadFactorization (24*(p*t)+1) := by
  have h6 : 4*t*h=24 := by rw [Nat.mul_assoc,hs]
  rw [h6, ← exactTest (by omega)]
  constructor
  · rintro ⟨R,hR,hD⟩ no
    exact no ⟨R,hD,by omega⟩
  · intro yes
    obtain ⟨R,hD,hR⟩ := Classical.byContradiction yes
    exact ⟨R,by omega,hD⟩

theorem witness {p t h : Nat} (hs : t*h=6)
    (good : ¬ BadFactorization (24*(p*t)+1)) : ∃ R, Witness p R := by
  obtain ⟨R,hR,hD⟩ := (slice hs).mpr good
  exact ⟨R,factorCriterion.mpr ⟨t,h,hR,hD⟩⟩

#print axioms exactTest
#print axioms slice
#print axioms witness
end Factor24

namespace Factor24
open TypeIIDescent

theorem small {D : Nat} (hd : D%24=1) (h : Hit D 23) :
    ∃ R, R∣D ∧ R%24=23 ∧ R*R ≤ D := by
  obtain ⟨r,⟨s,e⟩,hr⟩ := h
  have hs : s%24 = 23 := by
    rw [e,Nat.mul_mod,hr] at hd
    omega
  rw [e]
  by_cases hle : r ≤ s
  · exact ⟨r,Nat.dvd_mul_right _ _,hr,Nat.mul_le_mul_left _ hle⟩
  · exact ⟨s,Nat.dvd_mul_left _ _,hs,Nat.mul_le_mul_right _ (Nat.le_of_not_ge hle)⟩

/-- For hard inputs (in fact any p ≥ 324) the small witness stays in
the *same* slice and satisfies both the square-root and linear cutoff. -/
theorem bounded {p t h : Nat} (hp : 324 ≤ p) (hs : t*h=6)
    (good : ¬ BadFactorization (24*(p*t)+1)) :
    ∃ R, R%24=23 ∧ R∣24*(p*t)+1 ∧ R*R ≤ 24*(p*t)+1 ∧
      3*R ≤ 2*p+3 ∧ Witness p R := by
  have hd : (24*(p*t)+1)%24 = 1 := by omega
  have hit : Hit (24*(p*t)+1) 23 :=
    Classical.byContradiction (fun no => good ((exactTest hd).mp no))
  obtain ⟨R,hr,he,hsmall⟩ := small hd hit
  have h6 : 4*t*h = 24 := by rw [Nat.mul_assoc,hs]
  refine ⟨R,he,hr,hsmall,?_,factorCriterion.mpr ⟨t,h,?_,?_⟩⟩
  · have tl : t ≤ 6 := Nat.le_of_dvd (by decide) ⟨h,hs.symm⟩
    have upt := Nat.mul_le_mul_left p tl
    by_cases hle : 216 ≤ R
    · have lor := Nat.mul_le_mul_right R hle
      omega
    · omega
  · rw [h6]; omega
  · rw [h6]; exact hr

#print axioms bounded
end Factor24

namespace Factor24

def Atom (D r : Nat) : Prop := ∃ q, Prime q ∧ q∣D ∧ q%24=r

theorem hitAtom {D r : Nat} (h : Atom D r) : Hit D r := by
  obtain ⟨q,_,hq,hr⟩ := h
  exact ⟨q,hq,hr⟩

/-- The residue search needs one, two, or three prime factors only. -/
def Pattern (D : Nat) : Prop :=
  Atom D 23 ∨
  (Atom D 5 ∧ Atom D 19) ∨
  (Atom D 7 ∧ Atom D 17) ∨
  (Atom D 11 ∧ Atom D 13) ∨
  (Atom D 5 ∧ Atom D 7 ∧ Atom D 13) ∨
  (Atom D 5 ∧ Atom D 11 ∧ Atom D 17) ∨
  (Atom D 7 ∧ Atom D 11 ∧ Atom D 19) ∨
  (Atom D 13 ∧ Atom D 17 ∧ Atom D 19)

private theorem avoid {D : Nat} (no : ¬ Pattern D) :
  (¬ Atom D 13 ∧ ¬ Atom D 17 ∧ ¬ Atom D 19 ∧ ¬ Atom D 23) ∨
  (¬ Atom D 7 ∧ ¬ Atom D 11 ∧ ¬ Atom D 19 ∧ ¬ Atom D 23) ∨
  (¬ Atom D 5 ∧ ¬ Atom D 11 ∧ ¬ Atom D 17 ∧ ¬ Atom D 23) ∨
  (¬ Atom D 5 ∧ ¬ Atom D 7 ∧ ¬ Atom D 13 ∧ ¬ Atom D 23) := by
  unfold Pattern at no
  grind

theorem sparse {D : Nat} (hd : D%24=1) : Hit D 23 ↔ Pattern D := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    apply (exactTest hd).mpr _ hit
    have atom : ∀ q, Prime q → q∣D → Atom D (q%24) := fun q hp h => ⟨q,hp,h,rfl⟩
    rcases avoid no with h|h|h|h
    · left; intro q hp hq; have := classes hd hq; have hr := atom q hp hq; unfold Plane; grind
    · right; left; intro q hp hq; have := classes hd hq; have hr := atom q hp hq; unfold Plane; grind
    · right; right; left; intro q hp hq; have := classes hd hq; have hr := atom q hp hq; unfold Plane; grind
    · right; right; right; intro q hp hq; have := classes hd hq; have hr := atom q hp hq; unfold Plane; grind
  · rintro (h|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j,k⟩|⟨h,j,k⟩|⟨h,j,k⟩|⟨h,j,k⟩)
    · exact hitAtom h
    · exact closed hd (hitAtom h) (hitAtom j)
    · exact closed hd (hitAtom h) (hitAtom j)
    · exact closed hd (hitAtom h) (hitAtom j)
    all_goals exact closed hd (closed hd (hitAtom h) (hitAtom j)) (hitAtom k)

#print axioms sparse
end Factor24

namespace Factor24
open TypeIIDescent

set_option maxHeartbeats 1000000 in
private theorem check2521 :
    ∀ t : Fin 7, ∀ k : Fin 26, t.val ∣ 6 →
      ¬ (24*k.val+23 ∣ 24*(2521*t.val)+1) := by decide +kernel

/-- An explicit obstruction for all four slices. This does NOT obstruct
the conjecture: see the immediately following witness outside these slices. -/
theorem gap2521 {t h : Nat} (hs : t*h = 6) :
    BadFactorization (24*(2521*t)+1) := by
  have hd : (24*(2521*t)+1)%24 = 1 := by omega
  apply (exactTest hd).mp
  intro hit
  obtain ⟨R,hR,hr,hr2⟩ := small hd hit
  have dv : t ∣ 6 := ⟨h,hs.symm⟩
  have tl := Nat.le_of_dvd (by decide : 0 < 6) dv
  have rl : R < 624 := by
    by_cases hle : 624 ≤ R
    · have lo := Nat.mul_le_mul hle hle
      omega
    · omega
  have eq : 24*(R/24)+23=R := by omega
  apply check2521 ⟨t,by omega⟩ ⟨R/24,by omega⟩ dv
  change 24*(R/24)+23 ∣ 24*(2521*t)+1
  rw [eq]; exact hR

theorem outside2521 : Witness 2521 47 :=
  ⟨4,3,1,by decide,by decide⟩

/-- An explicit composite hit for t=6 and h=1: 527 = 17 * 31. -/
theorem inside14401 : Witness 14401 527 :=
  ⟨22,6,1,by decide,by decide⟩

#print axioms gap2521
#print axioms outside2521
#print axioms inside14401
end Factor24

namespace Factor24
open TypeIIDescent

/-- A necessary condition on any putative counterexample. In particular
the simultaneous obstruction is necessary, not sufficient. -/
theorem necessary {p : Nat} (positive : 0 < p)
    (failure : ¬ ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4*x*y*z = p*(x*y+x*z+y*z)) :
    ∀ t, t ∣ 6 → BadFactorization (24*(p*t)+1) := by
  rintro t ⟨h,e⟩
  apply Classical.byContradiction
  intro good
  obtain ⟨R,w⟩ := witness e.symm good
  exact failure (denominators positive w)

#print axioms necessary
end Factor24
