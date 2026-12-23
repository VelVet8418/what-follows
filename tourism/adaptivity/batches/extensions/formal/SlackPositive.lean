import SlackCertificates
namespace SixSlack
/-- If t-δ ≤ L, a low answer at a admits a passing allocation. -/
theorem posLow {A a b u L t δ d K e f : Nat}
    (hA : A > a) (ha : a ≥ u) (hu : u > L) (hb : b = t+d)
    (hk : K=e+f+d+δ) (ht : t ≤ δ+L) :
    let k := t-δ
    u ≤ A ∧ k ≤ b ∧ L-k ≤ a ∧ L-k < u ∧ u+k+(L-k)=u+L ∧ e+f+(b-k) ≤ K := by
  dsimp
  omega

/-- At the triple endpoint when G ≥ L+δ+1 all 20 triples miss the first threshold. -/
theorem posHigh {z t q δ G L A a c : Nat} (hl : L ≥ 1)
    (hz : z ≥ L) (ht : t > δ+L) (hq : q+δ ≥ L)
    (hd : δ ≥ 1) (hg : G ≥ L+δ+1) (hA : A ≥ G) (ha : a ≥ 1) (hc : c > δ) :
    G-δ-1 ≤ A ∧ 1 ≤ a ∧ δ ≤ c ∧ G-δ-1+δ+1=G ∧
    Bound z q t (G-δ-1) δ 1 (z+q+t+G-L-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try unfold Bound
  all_goals repeat' first | apply And.intro | omega

theorem posMiddle {A a b u L t δ d K e f G : Nat}
    (hA : A > a) (ha : a ≥ u) (hu : u > L) (hb : b = t+d)
    (hk : K=e+f+d+δ) (ht : t+G=u+L+δ) (hg : L ≤ G) (hg' : G ≤ L+δ) :
    L ≤ A ∧ u ≤ b ∧ 0 < u ∧ e+f+(b-u) ≤ K := by omega

/-- Saturating m as far as possible would permit substitution unless
    it can contain G+1 with the requisite reserve. -/
theorem posReserve {m G d e f : Nat}
    (h₁ : m-min m (G+1) ≥ d+1)
    (h₂ : m-min m (G+1) ≥ e)
    (h₃ : m-min m (G+1) ≥ f) :
    m ≥ G+1+max e (max f (d+1)) := by omega

theorem posStep {m G d e f L t δ : Nat} (ht : t > δ+L)
    (hg : G < L) (hf : f ≥ δ) (hd : δ ≥ 1)
    (hm : m ≥ G+1+max e (max f (d+1))) :
    let s := min δ (m-G-d-1)
    1 ≤ s ∧ s ≤ δ ∧ s ≤ f ∧ t-s-1+1=t-s ∧
    m-G ≥ e ∧ m-G ≥ f-s ∧ m-G ≥ d+s+1 ∧
    (s = δ ∨ (m ≥ G+1 ∧ d+s+1 = m-G ∧ d+s+1 > m-(G+1))) := by
  dsimp
  omega

/-- G positive and G zero are both covered. When G=0 the second placement
    additionally gives the distinct source A. -/
theorem posFail {A n m G e f r V : Nat} (ha : A > n) (hn : n > m)
    (hg : m > G) (he : m-G ≥ e) (hf : m-G ≥ f) (hr : m-G ≥ r)
    (hv : V = A+n+m-G) :
    Bound (A-G) (n-1) m e f r (V-1) ∧
    (G = 0 → Bound (A-1) n m e f r (V-1)) ∧
    (r=m-G → A+n+r ≥ V) := by
  refine ⟨peak ?_ ?_, ?_, ?_⟩
  · unfold Dom
    omega
  · omega
  · intro h
    apply peak
    · unfold Dom
      omega
    · omega
  · omega

#print axioms posLow
#print axioms posHigh
#print axioms posMiddle
#print axioms posReserve
#print axioms posStep
#print axioms posFail
