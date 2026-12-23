import StrictBase
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

variable (g : Game z e J A a b c L K T H p)

theorem Win.ab (h : Win z e J A a b c L K q x i j k) : Win z e J A b a c L K q x j i k := ⟨h.1.ab,h.2.ab⟩

theorem Fit.ab (h : Fit J A a b c T q x i j k) : Fit J A b a c T q x j i k := by unfold Fit at *; omega
theorem Game.abSwap (g : Game z e J A a b c L K T H p) : Game z e J A b a c L K T H p := by
  have := g.sum
  refine ⟨g.Jp,g.bp,g.ap,g.cp,g.Ab,g.Aa,g.Ac,g.ab.symm,g.bc,g.ac,g.lp,g.kp,by omega,?_,?_⟩
  · intro q; have := g.range q; omega
  intro q x i j k y d t w h h' ok hA ha hb hc
  exact (g.run h.ab h'.ab ok.ab hA hb ha hc).ab

theorem Win.bc (h : Win z e J A a b c L K q x i j k) : Win z e J A a c b L K q x i k j := ⟨h.1.bc,h.2.bc⟩

theorem Fit.bc (h : Fit J A a b c T q x i j k) : Fit J A a c b T q x i k j := by unfold Fit at *; omega
theorem Game.bcSwap (g : Game z e J A a b c L K T H p) : Game z e J A a c b L K T H p := by
  have := g.sum
  refine ⟨g.Jp,g.ap,g.cp,g.bp,g.Aa,g.Ac,g.Ab,g.ac,g.ab,g.bc.symm,g.lp,g.kp,by omega,?_,?_⟩
  · intro q; have := g.range q; omega
  intro q x i j k y d t w h h' ok hA ha hb hc
  exact (g.run h.bc h'.bc ok.bc hA ha hc hb).bc

theorem Jump.bcSwap (h : Jump z e J A a b c L K T p q u G) : Jump z e J A a c b L K T p q u G := by
  have := h.room
  refine ⟨h.pick,h.jq,h.up,h.ua,h.sum,by omega,?_,?_⟩
  · intro x j k xa jc kb s; exact (h.pass xa kb jc (by omega)).bc
  intro x j k xa jc kb s pass; exact h.fail xa kb jc (by omega) pass.bc

def rev (J : Nat) (p : Nat → Nat) (q : Nat) := p (J-q)
theorem Fit.revFit (h : Fit J A a b c T q x i j k) (sum : T+H=J+A+a+b+c) :
    Fit J A a b c H (J-q) (A-x) (a-i) (b-j) (c-k) := by unfold Fit at *; omega

theorem Win.revWin (h : Win z e J A a b c L K q x i j k) (hf : Fit J A a b c T q x i j k) :
    Win e z J A a b c K L (J-q) (A-x) (a-i) (b-j) (c-k) := by
  unfold Fit at hf
  refine ⟨h.2,?_⟩
  rw [show J-(J-q)=q by omega,show A-(A-x)=x by omega,show a-(a-i)=i by omega,show b-(b-j)=j by omega,show c-(c-k)=k by omega]
  exact h.1

theorem Game.revGame (g : Game z e J A a b c L K T H p) : Game e z J A a b c K L H T (rev J p) := by
  have := g.sum
  refine ⟨g.Jp,g.ap,g.bp,g.cp,g.Aa,g.Ab,g.Ac,g.ab,g.ac,g.bc,g.kp,g.lp,
    by omega,fun q => g.range (J-q),?_⟩
  intro q x i j k y d t w h h' ok hA ha hb hc
  have s : H+T=J+A+a+b+c := by omega
  have r := g.run (h.revFit s) (h'.revFit s) (ok.revWin h)
    (fun he => congrArg (A-·) (hA he)) (fun he => congrArg (a-·) (ha he))
    (fun he => congrArg (b-·) (hb he)) (fun he => congrArg (c-·) (hc he))
  refine ⟨?_,r.1⟩
  have v := r.2
  unfold Fit at h'
  rw [show J-(J-q)=q by omega,show A-(A-y)=y by omega,show a-(a-d)=d by omega,show b-(b-t)=t by omega,show c-(c-w)=w by omega] at v
  exact v
