import StrictRight
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


def Guard (n e f d : Nat) := n ≥ e ∧ n ≥ f ∧ n ≥ d+1
def Easy (z q u L G : Nat) := G ≤ L ∨ z < L ∨ q < L ∨ u < L

theorem guardFail (eq : e+f+d=K) (hx : Guard x e f d)
    (hj : Guard j e f d) (hk : Guard k e f d) : ¬Low K e f x (d+1) j k := by
  unfold Guard at *
  unfold Low
  omega

theorem Game.thirdNext (g : Game z e J A a b c L K T H p) (jq : q ≤ J) (ua : u ≤ a) (up : u>0) (sum : T=q+u+G)
    (eq : e+(J-q)+(a-u)=K) (easy : Easy z q u L G)
    (le : G ≤ A) (xa : Guard (A-G) e (J-q) (a-u))
    (xb : Guard (b-1) e (J-q) (a-u)) (xc : Guard c e (J-q) (a-u)) :
    Jump z e J A a b c L K T p q u G := by
  have := g.Ab; have := g.bp
  have pass (x j : Nat) (s : x+j=G) (sj : j ≤ 1) : Win z e J A a b c L K q x u j 0 := by
    unfold Easy at easy
    constructor <;> unfold Low <;> omega
  have bad : ¬Win z e J A a b c L K q G (u-1) 1 0 := by
    intro h; have r := h.2
    rw [show a-(u-1)=a-u+1 by omega] at r
    exact guardFail eq xa xb xc r
  have eb : Edge z e J A a b c L K T p q u G b :=
    g.edge jq up ua sum le (Nat.zero_le b) (Nat.zero_le c) (by omega)
      le (by omega) (Nat.zero_le c) (by omega) (pass G 0 (by omega) (by omega)) bad (by omega)
  have ea : Edge z e J A a b c L K T p q u G A := by
    by_cases nz : 0 < G
    · exact g.edge jq up ua sum (by omega) (by omega) (Nat.zero_le c) (by omega)
        le (by omega) (Nat.zero_le c) (by omega) (pass (G-1) 1 (by omega) (by omega)) bad (by omega)
    have other : ¬Win z e J A a b c L K q 1 (u-1) 0 0 := by
      intro h; have r := h.2
      rw [show a-(u-1)=a-u+1 by omega] at r
      exact guardFail eq (by unfold Guard at *; omega) (by unfold Guard at *; omega) xc r
    exact g.edge jq up ua sum le (Nat.zero_le b) (Nat.zero_le c) (by omega)
      (by omega) (Nat.zero_le b) (Nat.zero_le c) (by omega)
      (pass G 0 (by omega) (by omega)) other (by omega)
  exact ea.two eb (by omega)

theorem Jump.easy (g : Game z e J A a b c L K T H p) (h : Jump z e J A a b c L K T p q u G) : Easy z (q-1) (u+1) L G := by
  unfold Easy
  have := h.small g; have := g.lp; have := g.bp; have := g.cp; have := h.up
  apply Classical.byContradiction; intro bad
  by_cases l : L=1
  · have r := (h.pass (x := G-1) (j := 1) (k := 0) (by omega) (by omega) (by omega) (by omega)).1
    unfold Low at r; omega
  have r := (h.pass (x := G-2) (j := 1) (k := 1) (by omega) (by omega) (by omega) (by omega)).1
  unfold Low at r; omega

theorem Jump.left (g : Game z e J A a b c L K T H p) (h : Jump z e J A a b c L K T p q u G) (s : Third e J A a b c K q u G)
    (hj : q > 0) (hu : u < a) : Jump z e J A a b c L K T p (q-1) (u+1) G := by
  have := h.jq; have := h.sum; have := h.small g; have := g.bc
  have easy := h.easy g
  unfold Third Big at s
  by_cases bc : b > c
  · exact g.thirdNext (by omega) (by omega) (by omega) (by omega) (by omega) easy (by omega)
      (by unfold Guard; omega) (by unfold Guard; omega) (by unfold Guard; omega)
  exact (g.bcSwap.thirdNext (by omega) (by omega) (by omega) (by omega) (by omega) easy (by omega)
    (by unfold Guard; omega) (by unfold Guard; omega) (by unfold Guard; omega)).bcSwap
#print axioms Jump.left
