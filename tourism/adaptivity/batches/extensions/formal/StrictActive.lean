import StrictTriple
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


def Active (z e J A a b c L K T : Nat) (p : Nat → Nat) :=
  ∃ q x i j k y n t w, p q = a ∧ Fit J A a b c T q x i j k ∧ Fit J A a b c T q y n t w ∧
    Win z e J A a b c L K q x i j k ∧ ¬Win z e J A a b c L K q y n t w

theorem Game.rise (g : Game z e J A a b c L K T H p) {y n : Nat} (pick : p q=a) (h : Fit J A a b c T q x i j k)
    (h' : Fit J A a b c T q y n t w) (yes : Win z e J A a b c L K q x i j k) (no : ¬Win z e J A a b c L K q y n t w)
    (lt : n<i) :
    HasS z e J A a b c L K T p ∨ HasT z e J A a b c L K T p := by
  have := g.Aa; have := g.ab; have := g.ac
  have hf := h'; unfold Fit at hf
  have bad : ∀ {X Y Z}, Fit J A a b c T q X n Y Z → ¬Win z e J A a b c L K q X n Y Z := by
    intro X Y Z fit ok
    exact no (g.run fit h' ok (by omega) (by omega) (by omega) (by omega))
  obtain ⟨u,G,jump⟩ := g.find pick lt h yes (by omega) bad
  exact jump.ends g

theorem Active.ends (g : Game z e J A a b c L K T H p) (h : Active z e J A a b c L K T p) :
    (HasS z e J A a b c L K T p ∨ HasT z e J A a b c L K T p) ∨
    (HasS e z J A a b c K L H (rev J p) ∨ HasT e z J A a b c K L H (rev J p)) := by
  obtain ⟨q,x,i,j,k,y,n,t,w,pick,h,h',yes,no⟩ := h
  by_cases lt : n<i
  · exact .inl (g.rise pick h h' yes no lt)
  have cut := g.cut h h' yes no
  have := g.Aa; have := g.ab; have := g.ac
  have hf := h; have hf' := h'; unfold Fit at hf hf'
  have revpick : rev J p (J-q)=a := by unfold rev; rw [show J-(J-q)=q by omega]; exact pick
  right
  apply g.revGame.rise revpick (h.revFit g.sum) (h'.revFit g.sum) (yes.revWin h) _ (by omega)
  intro ok
  have r := ok.revWin (h'.revFit g.sum)
  rw [show J-(J-q)=q by omega,show A-(A-y)=y by omega,show a-(a-n)=n by omega,show b-(b-t)=t by omega,show c-(c-w)=w by omega] at r
  exact no r

theorem reversedUni (g : Game z e J A a b c L K T H p) (h : Uni z e J A a b c L K T q x G) :
    ∃ n x G, Uni e z J A b a c K L H n x G := by
  have := h.room
  exact ⟨_,_,a+b+c-G,h.dual g (by omega)⟩

theorem paired (g : Game z e J A a b c L K T H p) (h : Active z e J A a b c L K T p) (k : Active z e J A b a c L K T p) :
    ((p J=a ∧ p 0=b) ∨ (p 0=a ∧ p J=b)) ∧ (∀ x n G, ¬Uni z e J A a b c L K T n x G) := by
  rcases h.ends g with (⟨q,u,s⟩|⟨q,u,G,s⟩)|(⟨q,u,s⟩|⟨q,u,G,s⟩) <;>
    rcases k.ends g.abSwap with (⟨v,t,r⟩|⟨v,t,w,r⟩)|(⟨v,t,r⟩|⟨v,t,w,r⟩)
  · exact False.elim (g.ab (s.reply.symm.trans r.reply))
  · exact False.elim (diffRole g s r)
  · obtain ⟨left,right⟩ := doubleStrong g s r; exact ⟨.inl left,right⟩
  · exact False.elim (sameRow g s r)
  · exact False.elim (diffRole g.abSwap r s)
  · exact False.elim (g.ab (s.reply.symm.trans r.reply))
  · exact False.elim (sameRow g.revGame.abSwap r s.twice)
  · exact False.elim (doubleTriple g s r)
  · obtain ⟨⟨x,y⟩,right⟩ := doubleStrong g.abSwap r s
    refine ⟨.inr ⟨y,x⟩,?_⟩
    intro i n G ok
    apply right i n G
    have := ok.room
    refine ⟨ok.jq,ok.xa,by omega,ok.sum,?_⟩
    intro j i k hj hi hk sum
    exact (ok.pass hi hj hk (by omega)).ab
  · exact False.elim (sameRow g.revGame s r.twice)
  · exact False.elim (g.ab (s.reply.symm.trans r.reply))
  · exact False.elim (diffRole g.revGame s r)
  · exact False.elim (sameRow g.abSwap r s)
  · exact False.elim (doubleTriple g.abSwap r s)
  · exact False.elim (diffRole g.revGame.abSwap r s)
  · exact False.elim (g.ab (s.reply.symm.trans r.reply))
#print axioms paired
