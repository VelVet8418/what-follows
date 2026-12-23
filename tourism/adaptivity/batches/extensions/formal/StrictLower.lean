import StrictEnds
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem distribute (h : G ≤ A+b+c) : ∃ x j k, x ≤ A ∧ j ≤ b ∧ k ≤ c ∧ x+j+k=G := by
  let x := min A G
  let j := min b (G-x)
  refine ⟨x,j,G-x-j,?_,?_,?_,?_⟩ <;> simp only [j,x] <;> omega

theorem Game.find (g : Game z e J A a b c L K T H p) {n i x j k : Nat}
    (pick : p q = a) (low : n<i) (h : Fit J A a b c T q x i j k) (yes : Win z e J A a b c L K q x i j k)
    (space : T ≤ q+n+A+b+c)
    (bad : ∀ {y l m}, Fit J A a b c T q y n l m → ¬Win z e J A a b c L K q y n l m) :
    ∃ u G, Jump z e J A a b c L K T p q u G := by
  have hf := h; unfold Fit at hf
  by_cases prev : ∃ y l m, Fit J A a b c T q y (i-1) l m ∧ Win z e J A a b c L K q y (i-1) l m
  · obtain ⟨y,l,m,fh,ok⟩ := prev
    by_cases eq : n=i-1
    · subst n; exact False.elim (bad fh ok)
    exact g.find pick (by omega : n<i-1) fh ok space bad
  obtain ⟨y,l,m,hy,hl,hm,sum⟩ := distribute (show x+j+k+1 ≤ A+b+c by omega)
  have fh : Fit J A a b c T q y (i-1) l m := by unfold Fit; omega
  exact ⟨i,x+j+k,g.jump pick (by omega) rfl h fh yes (fun ok => prev ⟨y,l,m,fh,ok⟩)⟩
termination_by i
decreasing_by omega

theorem Jump.down (g : Game z e J A a b c L K T H p) (h : Jump z e J A a b c L K T p q u G)
    (low : i<u) (fit : Fit J A a b c T q x i j k) (ok : Win z e J A a b c L K q x i j k) :
    ∃ v w, Jump e z J A a b c K L H (rev J p) (J-q) v w := by
  have := h.ua; have := h.up; have := h.sum; have := h.jq; have := g.sum
  have le : i < u-1 := by
    by_cases eq : i=u-1
    · subst i
      unfold Fit at fit
      exact False.elim (h.fail fit.2.1 fit.2.2.2.1 fit.2.2.2.2.1 (by omega) ok)
    omega
  have pick : rev J p (J-q)=a := by unfold rev; rw [show J-(J-q)=q by omega]; exact h.pick
  apply g.revGame.find (n := a-(u-1)) pick (by omega) (fit.revFit g.sum) (ok.revWin fit) (by omega)
  intro y l m fy yes
  have r := yes.revWin fy
  rw [show J-(J-q)=q by omega,show a-(a-(u-1))=u-1 by omega] at r
  unfold Fit at fy
  exact h.fail (by omega) (by omega) (by omega) (by omega) r

theorem SFin.lower (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u)
    (off : e < K ∨ q=J) (low : i<u) (fit : Fit J A a b c T q x i j k) : ¬Win z e J A a b c L K q x i j k := by
  intro ok
  obtain ⟨v,w,h⟩ := s.jump.down g low fit ok
  have := s.hz; have := s.hq; have := s.jump.jq; have := g.lp; have := g.kp
  rcases h.classify g.revGame with r|r
  · unfold Strong at r; omega
  have := r.1; omega
#print axioms SFin.lower
