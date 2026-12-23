import StrictPair
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem extremeFacts (yes : Low K e f (A-L) (a-u) b c)
    (bad : ¬Low K e f (A-u) (a-L) b c)
    (ua : u ≤ a) (ha : A>a) (hu : u=L+1) (he : e ≥ K) (hb : b>K) (hc : c>0) (hf : f>0) :
    a-u+f+c=K ∧ c<A-L ∧ f<A-L := by
  unfold Low at *
  omega

theorem extremeZero (yes : Low K e 0 (A-L) (a-u) b c)
    (bad : ¬Low K e 0 (A-u) (a-L) b c)
    (ua : u ≤ a) (ha : A>a) (hu : u>L) (_he : e ≥ K) (hb : b>K) :
    a-u+min e c ≤ K := by
  unfold Low at *
  omega

theorem extremeClash (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (hb : b>K) (he : e ≥ K)
    (qj : q<J) (facts : a-u+(J-q)+c=K ∧ c<A-L ∧ J-q<A-L) : False := by
  have hu : u=L+1 := by have := s.terminal; omega
  have := g.Aa; have := s.jump.ua; have := g.cp; have := g.lp
  have h₀ : ¬Win z e J A a b c L K (q+1) L (L-1) 1 0 := by
    intro ok; have r := ok.2; unfold Low at r; omega
  have h₁ : Win z e J A a b c L K (q+1) (L-1) L 1 0 := by
    constructor <;> unfold Low <;> omega
  have h₂ : Win z e J A a b c L K (q+1) L (L-1) 0 1 := by
    constructor <;> unfold Low <;> omega
  have := s.jump.sum
  have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h₁ h₀
  have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h₂ h₀
  have := g.Ab; have := g.Ac; have := g.ab; have := g.ac
  omega
