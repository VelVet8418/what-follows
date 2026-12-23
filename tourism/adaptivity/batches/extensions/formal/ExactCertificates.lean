import SlackCertificates
namespace SixSlack

/-- In the h=3 concentration case with a=D, a depleted outsider defeats
    the test even at the largest permissible values for the other entries. -/
theorem exactD {p l n D e f : Nat} (hp : p>D) (hl : l>D) (hn : n>D)
    (he : e < p) (hf : f < p) (he' : e < l) (hf' : f < l)
    (he'' : e < n) (hf'' : f < n) :
    Bound (p-1) l n D e f (p+l+n-1) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- a=C=D+1, h=2, one deduction at C and one at p in A,B. -/
theorem exactC {p l D e f : Nat} (hp : p>D) (hl : l>D)
    (he : e < D) (hf : f < D) :
    Bound (p-1) l D D e f (p+l+D-1) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- h=3 with the split allowed and D≥2, h=2 deductions at A and B. -/
theorem exactSplitD {A B C D e f : Nat} (ha : A>C) (hb : B>C) (hc : C>D)
    (he : e < C) (hf : f < C) :
    Bound (A-1) (B-1) C D e f (A+B+C-2) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- D=1, C≤W, W unchanged. W is the undeducted maximum,
    e' and 1 represent the remaining two outside members. -/
theorem exactFixedW {A B C W e' : Nat} (ha : A>B) (hb : B>C)
    (hc : C≥2) (hw : W ≥ C) (he : e' ≤ W) (he' : e' < B) :
    Bound (A-1) (B-1) W C e' 1 (A+B+W-2) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- D=1, C≤W, W decreases by one, p either A or B and l the other. -/
theorem exactDropW {p l C W e : Nat} (hp : p>C) (hl : l>C)
    (hc : C≥2) (hw : W ≥ C) (he : e < W) (he' : e < p) (he'' : e < l) :
    Bound (p-1) l (W-1) (C-1) e 1 (p+l+W-2) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- D alone succeeds at h=1 and f+1=C at h=2. A deduction from
    either larger entry cannot be repaired, even without the second deduction. -/
theorem exactSmall {p l C D e : Nat} (hp : p>C) (hl : l>C)
    (hc : C>D) (he : e<C) :
    Bound (p-1) l C C D e (p+l+C-1) := by
  apply peak
  · unfold Dom
    omega
  · omega

/-- Positive root: if the raised root is available, the three pairs each
    have two entries ≥2, and the decreased j entries are exactly B and A. -/
theorem exactRaise {A B J R z r : Nat} (ha : A>B) (hb : B≥2)
    (ht : R>z+A+B) (hr : R≤r+A+B) (hj : R-z-B ≤ J) :
    let z' := R-A-B
    z < z' ∧ z' ≤ r ∧ A ≤ J ∧ B ≤ J ∧
    R-z-B=A+(z'-z) ∧ R-z-A=B+(z'-z) ∧ A≥2 ∧ B≥2 := by
  dsimp
  omega

/-- Unread mass can always supply the missing support in the second batch. -/
theorem exactBatch {A B R z r p l : Nat}
    (hb : B ≥ 2) (ht : R > r+A+B) (hz : z ≤ r) (hp : p ≤ A) (hpl : p+l ≤ A+B)
    (hr : r ≥ 1) :
    (z=0 → R-z-p-l ≥ 2 ∧ R-z-p ≥ 3) ∧
    (z>0 → R-z-p-l ≥ 1 ∧ R-z-p ≥ 2) := by omega

#print axioms exactD
#print axioms exactC
#print axioms exactSplitD
#print axioms exactFixedW
#print axioms exactDropW
#print axioms exactSmall
#print axioms exactRaise
#print axioms exactBatch
