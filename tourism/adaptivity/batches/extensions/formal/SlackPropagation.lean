import SlackCertificates
namespace SixSlack

/-- Construct the transfer in the opening jump bound using the
    largest feasible concentration below saturation. -/
theorem jumpMove {a b u G E : Nat}
    (hu : u > 0) (ha : a ≥ u) (hb : b ≥ u)
    (hG : G+1 ≤ b+E) (hbad : G ≥ u-1+(b-a)) :
    let k := min G (b-1)
    k+1 ≤ b ∧ k ≤ G ∧ G-k ≤ E ∧
    max (u-1) (k+1) ≥ max u k ∧
    max (a-(u-1)) (b-(k+1)) ≥ max (a-u) (b-k) := by
  dsimp
  omega

/-- Strong move: among A,b,c at least two positions can absorb one.
    A and b may contain the mass, c is untouched. -/
theorem strongRoom {A b c L t : Nat} (hA : A > L) (hb : b > 0)
    (hc : c > 0) (hl : L > 0) (ht : t ≤ L) (ht' : t ≤ b) :
    1 ≤ c ∧ 1 ≤ L ∧
    ((L-t+1 ≤ A ∧ L-t+1 ≤ L) ∨ (t+1 ≤ b ∧ t+1 ≤ L)) := by omega

theorem strongFailure {z q u L i j k : Nat}
    (hz : z ≥ L) (hq : q ≥ L) (hu : u ≥ L+2)
    (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (ht : i+j+k=L+1) :
    Bound z (q+1) (u-2) i j k (z+q+u-1) := by
  unfold Bound
  repeat' first | apply And.intro | omega

/-- Case 3 residual failure after stepping left, including G=0. -/
theorem case3Failure {A b c G e f d V : Nat}
    (ha : A > b) (hb : b > c)
    (he : A-G > e) (hf : A-G > f) (hd : A-G ≥ d+2)
    (he' : c > e) (hf' : c > f) (hd' : c ≥ d+2)
    (hv : V=A+b+c-G) :
    Bound (A-G) (b-1) c e (f+1) d (V-1) ∧
    (G=0 → Bound (A-1) b c e (f+1) d (V-1)) := by
  refine ⟨peak ?_ ?_, ?_⟩
  · unfold Dom
    omega
  · omega
  · intro h
    apply peak
    · unfold Dom
      omega
    · omega

/-- Both clipped endpoints with their exact integer replies. -/
theorem endpoints {J T q u G L a e f K S V : Nat}
    (hq : q+f=J) (ht : T=q+u+G) (hu : u ≤ a) :
    ((G=L ∧ u>L ∧ (q=J ∨ u=L+1)) →
      q=min J (T-(2*L+1)) ∧ T-q=max (2*L+1) (T-J)) ∧
    ((e+f+(a-u)=K ∧ V+a+G=S ∧ (q=0 ∨ u=a)) →
      q=J+e-K ∧ T-q=min T (S-V)) := by omega

/-- If a universally passing A-answer exists, this distribution
    refutes q≥L and x_A≥L simultaneously. -/
theorem universalSplit {z q x L i j k : Nat} (hz : z ≥ L) (hq : q ≥ L)
    (hl : L > 0) (hx : x ≥ L) (hi : i > 0) (hj : j > 0) (ht : i+j+k>L) :
    Bound z q x i j k (z+q+x+i+j+k-L-1) := by
  unfold Bound
  repeat' first | apply And.intro | omega

/-- Explicit feasible allocation with y_a≥q and x_b≥β+1. -/
theorem universalPlace {a b c β q G H L : Nat} (ha : a > L) (hb : b > β)
    (hq : q < L) (hg : G > L) (hβ : L ≥ β) (hh : H ≥ q) (ht : G+H=a+b+c) :
    let j := min b G
    let k := min c (G-j)
    let i := G-j-k
    i+j+k=G ∧ i+q ≤ a ∧ j ≤ b ∧ j ≥ β+1 ∧ k ≤ c := by
  dsimp
  omega

#print axioms jumpMove
#print axioms strongRoom
#print axioms strongFailure
#print axioms case3Failure
#print axioms endpoints
#print axioms universalSplit
#print axioms universalPlace
