import SevenJump
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T q u G i j k x t f v w l : Nat} {p : Nat → Nat}

def Fit (J A a b c d T q x i j k l : Nat) : Prop :=
  q ≤ J ∧ x ≤ A ∧ i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ l ≤ d ∧ q+x+i+j+k+l = T

structure Game (z e J A a b c d L K T : Nat) (p : Nat → Nat) : Prop where
  ha : a ≤ A
  pb : 0 < b
  pc : 0 < c
  pd : 0 < d
  lp : 0 < L
  run : ∀ {q x i j k l X I Y Z W}, Fit J A a b c d T q x i j k l → Fit J A a b c d T q X I Y Z W →
    Win z e J A a b c d L K q x i j k l →
    (p q = 0 → x = X) → (p q = 1 → i = I) → (p q = 2 → j = Y) →
    (p q = 3 → k = Z) → (p q = 4 → l = W) → Win z e J A a b c d L K q X I Y Z W

theorem unsplit (hl : 0 < L) (hz : z ≥ L) (hq : q ≥ L)
    (hu : u > L) : ¬Low L z q (u-1) L 1 0 0 := by
  unfold Low
  omega

theorem Jump.swapFail (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u L) (pick : p q = 1) :
    ¬Low K e (J-q) (A-u) (a-L) b c d := by
  obtain ⟨_,hz,hq,hu⟩ := h.classify g.ha g.pb g.pc g.pd g.lp
  have := h.sum; have := h.ua; have := h.jq; have := g.ha; have := g.pb; have := g.lp
  intro y
  have yes : Win z e J A a b c d L K q u L 0 0 0 := by
    refine ⟨?_,y⟩
    unfold Low
    omega
  apply unsplit g.lp hz hq hu
  exact (g.run (by unfold Fit; omega) (by unfold Fit; omega) yes
    (by omega) (by omega) (by omega) (by omega) (by omega)).1

theorem restore (hf : 0 < f) (hu : L < u) (ha : u ≤ a) (haA : a ≤ A)
    (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (old : Low K e f (A-L) (a-u) b c d)
    (bad : ¬Low K e f (A-u) (a-L) b c d) :
    Low K e (f-1) (A-L) (a-u+1) b c d ∨
    Low K e (f-1) (A-L+1) (a-u+1) (b-1) c d ∨
    Low K e (f-1) (A-L+1) (a-u+1) b (c-1) d ∨
    Low K e (f-1) (A-L+1) (a-u+1) b c (d-1) := by
  unfold Low at *
  omega

theorem splitBad (hl : 0 < L) (hz : z ≥ L) (hq : q ≥ L)
    (hu : u ≥ L) (sx : x ≤ L) (sj : j ≤ L) (sk : k ≤ L) (sl : l ≤ L)
    (s : x+j+k+l=L+1) : ¬Low L z q x u j k l := by
  unfold Low
  omega

#print axioms restore

theorem Game.force (g : Game z e J A a b c d L K T p)
    (hz : z ≥ L) (hq : q ≥ L) (hu : u > L)
    (fit : Fit J A a b c d T q x u j k l) (sx : x ≤ L) (cnt : j+k+l ≤ 1)
    (s : x+j+k+l=L) (yes : Win z e J A a b c d L K q x u j k l) : p q = 1 := by
  have := g.lp; have := g.pb; have := g.pc; have := g.pd
  have ff := fit
  unfold Fit at ff
  have hj : j=0 → p q = 1 ∨ p q = 2 := by
    intro h0
    apply Classical.byContradiction
    intro bad
    have step : Fit J A a b c d T q x (u-1) 1 k l := by unfold Fit; omega
    have win := g.run fit step yes (by omega) (by omega) (by omega) (by omega) (by omega)
    exact splitBad g.lp hz hq (by omega) sx (by omega) (by omega) (by omega) (by omega) win.1
  have hk : k=0 → p q = 1 ∨ p q = 3 := by
    intro h0
    apply Classical.byContradiction
    intro bad
    have step : Fit J A a b c d T q x (u-1) j 1 l := by unfold Fit; omega
    have win := g.run fit step yes (by omega) (by omega) (by omega) (by omega) (by omega)
    exact splitBad g.lp hz hq (by omega) sx (by omega) (by omega) (by omega) (by omega) win.1
  have hl : l=0 → p q = 1 ∨ p q = 4 := by
    intro h0
    apply Classical.byContradiction
    intro bad
    have step : Fit J A a b c d T q x (u-1) j k 1 := by unfold Fit; omega
    have win := g.run fit step yes (by omega) (by omega) (by omega) (by omega) (by omega)
    exact splitBad g.lp hz hq (by omega) sx (by omega) (by omega) (by omega) (by omega) win.1
  omega
#print axioms Game.force
