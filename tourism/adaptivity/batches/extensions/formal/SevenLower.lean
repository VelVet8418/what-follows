import SevenPropagate
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T q u G i j k x t f v w l : Nat} {p : Nat → Nat}

theorem Game.lower (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T J u L) (pick : p J = 1) (hk : 0 < K)
    (lo : i < u) (fit : Fit J A a b c d T J x i j k l) :
    ¬Win z e J A a b c d L K J x i j k l := by
  intro yes
  generalize hm : u-i = m
  induction m generalizing i x j k l with
  | zero => omega
  | succ n ih =>
    have := h.sum; have := h.ua; have := g.ha
    have ff := fit; unfold Fit at ff
    have le : i+1<u := by
      by_cases he : i=u-1
      · subst i
        exact False.elim (h.fail (by omega) (by omega) (by omega) (by omega) (by omega) yes)
      omega
    have bad : ∀ {X Y Z W}, Fit J A a b c d T J X (i+1) Y Z W →
        ¬Win z e J A a b c d L K J X (i+1) Y Z W := by
      intro X Y Z W step passed
      exact ih le step passed (by omega)
    have jump : Jump e z J A a b c d K L (J+A+a+b+c+d-T) 0 (a-i)
        (A-x+(b-j)+(c-k)+(d-l)) := by
      refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
      · intro X Y Z W hx hy hz hw hs
        have fv : Fit J A a b c d T J (A-X) i (b-Y) (c-Z) (d-W) := by unfold Fit; omega
        have w := g.run fit fv yes (by omega) (by omega) (by omega) (by omega) (by omega)
        unfold Win at w ⊢
        rw [show J-J=0 by omega,show A-(A-X)=X by omega,show b-(b-Y)=Y by omega,
          show c-(c-Z)=Z by omega,show d-(d-W)=W by omega] at w
        rw [show a-(a-i)=i by omega]
        exact ⟨w.2,w.1⟩
      intro X Y Z W hx hy hz hw hs win
      have fv : Fit J A a b c d T J (A-X) (i+1) (b-Y) (c-Z) (d-W) := by unfold Fit; omega
      apply bad fv
      unfold Win at win ⊢
      rw [show a-(a-i-1)=i+1 by omega] at win
      rw [show J-J=0 by omega,show A-(A-X)=X by omega,show a-(i+1)=a-i-1 by omega,
        show b-(b-Y)=Y by omega,show c-(c-Z)=Z by omega,show d-(d-W)=W by omega]
      exact ⟨win.2,win.1⟩
    have := (jump.classify g.ha g.pb g.pc g.pd hk).2.2.1
    omega
#print axioms Game.lower
