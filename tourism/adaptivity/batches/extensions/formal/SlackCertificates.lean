import Std

namespace SixSlack

/-- All three indicated entries dominate all outside entries. -/
def Dom (a b c d e f : Nat) : Prop :=
  d ≤ a ∧ e ≤ a ∧ f ≤ a ∧ d ≤ b ∧ e ≤ b ∧ f ≤ b ∧ d ≤ c ∧ e ≤ c ∧ f ≤ c

/-- Every triple sum in this six-vector is at most n. -/
def Bound (a b c d e f n : Nat) : Prop :=
  a+b+c ≤ n ∧ a+b+d ≤ n ∧ a+b+e ≤ n ∧ a+b+f ≤ n ∧
  a+c+d ≤ n ∧ a+c+e ≤ n ∧ a+c+f ≤ n ∧
  a+d+e ≤ n ∧ a+d+f ≤ n ∧ a+e+f ≤ n ∧
  b+c+d ≤ n ∧ b+c+e ≤ n ∧ b+c+f ≤ n ∧
  b+d+e ≤ n ∧ b+d+f ≤ n ∧ b+e+f ≤ n ∧
  c+d+e ≤ n ∧ c+d+f ≤ n ∧ c+e+f ≤ n ∧ d+e+f ≤ n

theorem peak {a b c d e f n : Nat} (h : Dom a b c d e f) (k : a+b+c ≤ n) :
    Bound a b c d e f n := by
  unfold Dom at h
  unfold Bound
  repeat' first | constructor | omega

/-- The two successful comparisons force disjoint queries. -/
theorem disjoint {p i j k l : Nat}
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (first : p = i ∨ p = j) (second : p = k ∨ p = l) : False := by omega

/-- Ordered jump case 3, after moving all u to A: no substitution of
    one, two or three outside members restores the witness. -/
theorem orderedCase {A a u G b c e f : Nat} (ha : A > a) (hu : a ≥ u)
    (hg : u ≥ G+2)
    (h₁ : b ≥ a-u+2) (h₂ : c ≥ a-u+2)
    (h₃ : b > e) (h₄ : b > f) (h₅ : c > e) (h₆ : c > f)
    (h₇ : A-G > e) (h₈ : A-G > f) :
    Bound (A-u) b c (a-G) e f (A-G+b+c-1) := by
  unfold Bound
  repeat' first | constructor | omega

/-- A one-unit loss at j can be offset by replacing b in the witness. -/
theorem strongReplace {A b L : Nat} (ha : A > b) (hl : A > L) (hp : L ≥ 1)
    (hb : b ≥ 1) :
    let t := min L b
    t ≥ 1 ∧ t ≤ b ∧ t ≤ L ∧ A-(L-t) ≥ b+1 ∧ L-t < L := by
  dsimp
  omega

/-- The dangerous case G>L in propagation. For L≥2 the old placement
    has no triple reaching its threshold. -/
theorem case3Old {z q u G L : Nat}
    (hz : z ≥ L) (hq : q > L) (hu : u+1 ≥ L) (hg : G > L) (hl : L ≥ 2) :
    Bound z q u (G-2) 1 1 (z+q+u+G-L-1) := by
  unfold Bound
  repeat' first | constructor | omega

theorem case3OldOne {z q u G : Nat} (hz : z ≥ 1) (hq : q > 1)
    (hu : u ≥ 1) (hg : G > 1) :
    Bound z q u (G-1) 1 0 (z+q+u+G-2) := by
  unfold Bound
  repeat' first | constructor | omega

#print axioms orderedCase
#print axioms case3Old
