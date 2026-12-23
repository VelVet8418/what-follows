import StrictPair
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

theorem SFin.exchange (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) :
    Low K e (J-q) (A-L) (a-u) b c ∧ ¬Low K e (J-q) (A-u) (a-L) b c := by
  have := s.hz; have := s.hq; have := s.hu; have := s.jump.ua; have := s.jump.sum
  have := s.jump.jq; have := g.Aa; have := g.Ab; have := g.Ac; have := g.lp; have := g.kp
  have := g.ab; have := g.ac; have := g.bc; have := g.bp; have := g.cp
  refine ⟨(s.jump.pass (x := L) (by omega) (Nat.zero_le b) (Nat.zero_le c) (by omega)).2,?_⟩
  intro bad
  have yes : Win z e J A a b c L K q u L 0 0 := ⟨by unfold Low; omega,bad⟩
  have fail : ¬Win z e J A a b c L K q (u-1) L 1 0 := by
    intro ok; have := ok.1; unfold Low at this; omega
  have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) yes fail
  have := s.jump.pick
  omega

theorem negFacts (yes : Low K e f (A-L) (a-u) b c)
    (bad : ¬Low K e f (A-u) (a-L) b c)
    (hu : u=L+1) (ua : u ≤ a) (ha : A>a) (hc : c>e) (hw : e+c>K) (hf : e+f>K) :
    a-u+b+min e f=K ∧ b<A-L ∧ min e f<A-L := by
  unfold Low at *
  omega

theorem negative (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : TFin z e J A b a c L K T p v t G) (neg : q<v) : False := by
  have hu : u=L+1 ∧ c>e ∧ e+c>K ∧ e+(J-q)>K ∧ q<J := by
    have := s.terminal
    have := r.jump.jq; have := r.jump.sum; have := r.jump.ua; have := r.jump.up
    have := r.terminal; have h := r.third; unfold Third Big at h
    omega
  obtain ⟨yes,bad⟩ := s.exchange g
  have fact := negFacts yes bad hu.1 s.jump.ua g.Aa hu.2.1 hu.2.2.1 hu.2.2.2.1
  clear yes bad
  have := s.hz; have := s.hq; have := s.hu; have := s.jump.ua; have := s.jump.sum
  have := s.jump.jq; have := g.Aa; have := g.Ab; have := g.Ac; have := g.lp; have := g.kp
  have := g.ab; have := g.ac; have := g.bc; have := g.bp; have := g.cp
  have w : c>K-e := by omega
  by_cases f : J-q ≤ e
  · have h0 : ¬Win z e J A a b c L K (q+1) L (L-1) 0 1 := by
      intro ok; have h := ok.2; unfold Low at h; omega
    have h1 : Win z e J A a b c L K (q+1) (L-1) L 0 1 := by
      constructor <;> unfold Low <;> omega
    have h2 : Win z e J A a b c L K (q+1) L (L-1) 1 0 := by
      constructor <;> unfold Low <;> omega
    have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h1 h0
    have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h2 h0
    omega
  have h0 : ¬Win z e J A a b c L K (q+1) L L 0 0 := by
    intro ok; have h := ok.2; unfold Low at h; omega
  have h1 : ¬Win z e J A a b c L K (q+1) (L-1) L 0 1 := by
    intro ok; have h := ok.2; unfold Low at h; omega
  have h2 : Win z e J A a b c L K (q+1) (L-1) L 1 0 := by
    constructor <;> unfold Low <;> omega
  have h3 : Win z e J A a b c L K (q+1) (L-1) (L+1) 0 0 := by
    constructor <;> unfold Low <;> omega
  have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h2 h0
  have := g.cut (by unfold Fit; omega) (by unfold Fit; omega) h3 h1
  omega
#print axioms negative
