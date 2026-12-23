import StrictSwap
import StrictJump
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem Game.cut (g : Game z e J A a b c L K T H p) {y n m l : Nat}
    (h : Fit J A a b c T q x i j k) (h' : Fit J A a b c T q y n m l)
    (pos : Win z e J A a b c L K q x i j k) (neg : ¬Win z e J A a b c L K q y n m l) :
    (p q = A ∧ x ≠ y) ∨ (p q = a ∧ i ≠ n) ∨ (p q = b ∧ j ≠ m) ∨ (p q = c ∧ k ≠ l) := by
  apply Classical.byContradiction; intro bad
  exact neg (g.run h h' pos (by omega) (by omega) (by omega) (by omega))

theorem Game.jump (g : Game z e J A a b c L K T H p) {y m l : Nat}
    (pick : p q = a) (up : 0 < u) (s : x+j+k = G)
    (h : Fit J A a b c T q x u j k) (h' : Fit J A a b c T q y (u-1) m l)
    (pos : Win z e J A a b c L K q x u j k) (neg : ¬Win z e J A a b c L K q y (u-1) m l) :
    Jump z e J A a b c L K T p q u G := by
  have := g.Aa; have := g.ab; have := g.ac
  have hf := h; have hg := h'
  unfold Fit at hf hg
  refine ⟨pick,by omega,up,by omega,by omega,by omega,?_,?_⟩
  · intro y j k hy hj hk s'
    exact g.run h (by unfold Fit; omega) pos (by omega) (by omega) (by omega) (by omega)
  intro X t w hX ht hw s' ok
  exact neg (g.run (by unfold Fit; omega) h' ok (by omega) (by omega) (by omega) (by omega))

theorem strongLift (old : Low K e f (A-L) d b c)
    (ha : A > L) (hb : A > b) (hc : A > c) (hp : L > 0) (fp : f > 0)
    (bp : b > 0) (cp : c > 0) :
    ∃ x j k, x ≤ A ∧ j ≤ b ∧ k ≤ c ∧ x+j+k=L ∧ (j=0 ∨ k=0) ∧
      Low K e (f-1) (A-x) (d+1) (b-j) (c-k) := by
  by_cases h : Low K e (f-1) (A-L) (d+1) b c
  · exact ⟨L,0,0,by omega,by omega,by omega,by omega,.inl rfl,h⟩
  by_cases v : Low K e (f-1) (A-(L-1)) (d+1) (b-1) c
  · exact ⟨L-1,1,0,by omega,by omega,by omega,by omega,.inr rfl,v⟩
  by_cases w : Low K e (f-1) (A-(L-1)) (d+1) b (c-1)
  · exact ⟨L-1,0,1,by omega,by omega,by omega,by omega,.inl rfl,w⟩
  by_cases r : Low K e (f-1) (A-(L-min L b)) (d+1) (b-min L b) c
  · exact ⟨L-min L b,min L b,0,by omega,by omega,by omega,by omega,.inr rfl,r⟩
  refine ⟨L-min L c,0,min L c,by omega,by omega,by omega,by omega,.inl rfl,?_⟩
  unfold Low at *
  omega
