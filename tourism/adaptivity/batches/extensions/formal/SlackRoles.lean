import SlackCertificates
namespace SixSlack
/-- The strong-strong interior case, order A,b,r,a,j,c in y. -/
theorem doubleInterior {A L b e α f c K V : Nat}
    (hl : L ≥ 1) (hb : b > K) (he : e ≥ K) (ha : A > α+L+1)
    (hf : 0 < f) (hc : 0 < c) (h₁ : α+f+c ≤ K)
    (h₂ : f < A-L) (h₃ : c < A-L) (hv : V = A-L+b+e) :
    Bound (A-L) (b-1) e (α+2) (f-1) c (V-1) ∧
    A-(L-1)+(b-1)+e ≥ V ∧ A-L+b+e ≥ V := by
  refine ⟨peak ?_ ?_, ?_, ?_⟩
  · unfold Dom
    omega
  all_goals omega

/-- Negative delta, fₛ ≤ e. -/
theorem negSmall {A L b e α f c w V : Nat}
    (hl : L ≥ 1) (hb : b ≥ 1) (he : f ≤ e) (ha : A > α+L+1)
    (hf : w < f) (hc : c > e) (h₁ : α+b+f = e+w)
    (h₂ : f < A-L) (h₃ : b < A-L) (hv : V = A-L+c+e) :
    Bound (A-L) (c-1) e (α+2) (f-1) b (V-1) ∧
    A-(L-1)+(c-1)+e ≥ V ∧ A-L+c+e ≥ V := by
  refine ⟨peak ?_ ?_, ?_, ?_⟩
  · unfold Dom
    omega
  all_goals omega

/-- Negative delta, fₛ > e. -/
theorem negLarge {A L b e α f c w V : Nat}
    (hl : L ≥ 1) (hb : b ≥ 1) (he : f > e) (ha : A > α+L+1)
    (hf : w < f) (hc : c > e) (hc' : c > w) (h₁ : α+b = w)
    (h₂ : e < A-L) (h₃ : b < A-L) (hv : V = A-L+c+f) :
    Bound (A-L) c (f-1) (α+1) e b (V-1) ∧
    Bound (A-(L-1)) (c-1) (f-1) (α+1) e b (V-1) ∧
    A-(L-1)+c+(f-1) ≥ V := by
  refine ⟨peak ?_ ?_, peak ?_ ?_, ?_⟩
  all_goals try unfold Dom
  all_goals omega

/-- Same-row transfer forces two independent failures. -/
theorem sameRow {A G a c u L q : Nat} (hl : L ≥ 1) (hu : u ≥ L+1)
    (ha : a ≥ u) (hc : c ≥ L+1) (hA : A-G ≥ L+1) (hq : q+u+L=A+a+c-G) :
    let p := q-(c-L)
    p ≥ L+1 ∧ q = p+(c-L) ∧
    Bound L p (u-1) c 1 0 (p+u+c-1) ∧
    Bound L p u (c-1) 1 0 (p+u+c-1) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try unfold Bound
  all_goals repeat' first | apply And.intro | omega

/-- The final arithmetic contradiction for two triple endpoints. -/
theorem twoTriple {A a b c H h qx qy J d g : Nat}
    (h₁ : H < a) (h₂ : h < b) (h₃ : qy+H+h = qx+A+a+b+c)
    (h₄ : qy ≤ J) (h₅ : qx = J ∨ d = 0) (h₆ : qy = 0 ∨ g = 0)
    (h₇ : b-d ≤ H) (h₈ : a-g ≤ h) : False := by omega

#print axioms doubleInterior
#print axioms negSmall
#print axioms negLarge
#print axioms sameRow
#print axioms twoTriple
