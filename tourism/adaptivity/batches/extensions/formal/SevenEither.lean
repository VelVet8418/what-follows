import SevenNoUni
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T H q u G i j k x t f v w l y n m : Nat} {p : Nat → Nat}

def rev (J : Nat) (p : Nat → Nat) (q : Nat) := p (J-q)

theorem Fit.flip (h : Fit J A a b c d T q x i j k l) (sum : T+H=J+A+a+b+c+d) :
    Fit J A a b c d H (J-q) (A-x) (a-i) (b-j) (c-k) (d-l) := by unfold Fit at *; omega

theorem Win.flip (h : Win z e J A a b c d L K q x i j k l) (hf : Fit J A a b c d T q x i j k l) :
    Win e z J A a b c d K L (J-q) (A-x) (a-i) (b-j) (c-k) (d-l) := by
  unfold Fit at hf
  refine ⟨h.2,?_⟩
  rw [show J-(J-q)=q by omega,show A-(A-x)=x by omega,show a-(a-i)=i by omega,
    show b-(b-j)=j by omega,show c-(c-k)=k by omega,show d-(d-l)=l by omega]
  exact h.1

theorem Game.flip (g : Game z e J A a b c d L K T p)
    (kp : K>0) (sum : T+H=J+A+a+b+c+d) : Game e z J A a b c d K L H (rev J p) := by
  refine ⟨g.ha,g.pb,g.pc,g.pd,kp,?_⟩
  intro q x i j k l X I Y Z W h h' ok hA ha hb hc hd
  have s : H+T=J+A+a+b+c+d := by omega
  have r := g.run (h.flip s) (h'.flip s) (ok.flip h)
    (fun he => congrArg (A-·) (hA he)) (fun he => congrArg (a-·) (ha he))
    (fun he => congrArg (b-·) (hb he)) (fun he => congrArg (c-·) (hc he)) (fun he => congrArg (d-·) (hd he))
  refine ⟨?_,r.1⟩
  have v := r.2
  unfold Fit at h'
  rw [show J-(J-q)=q by omega,show A-(A-X)=X by omega,show a-(a-I)=I by omega,
    show b-(b-Y)=Y by omega,show c-(c-Z)=Z by omega,show d-(d-W)=W by omega] at v
  exact v

def Rise (z e J A a b c d L K T : Nat) (p : Nat → Nat) :=
  ∃ q u G, p q=1 ∧ Jump z e J A a b c d L K T q u G

theorem findJump {x i j k l : Nat} (g : Game z e J A a b c d L K T p)
    (pick : p q=1) (low : n<i) (h : Fit J A a b c d T q x i j k l)
    (yes : Win z e J A a b c d L K q x i j k l)
    (space : T ≤ q+n+A+b+c+d)
    (bad : ∀ {X Y Z W}, Fit J A a b c d T q X n Y Z W → ¬Win z e J A a b c d L K q X n Y Z W) :
    Rise z e J A a b c d L K T p := by
  have hf := h; unfold Fit at hf
  by_cases prev : ∃ X Y Z W, Fit J A a b c d T q X (i-1) Y Z W ∧ Win z e J A a b c d L K q X (i-1) Y Z W
  · obtain ⟨X,Y,Z,W,fh,ok⟩ := prev
    by_cases eq : n=i-1
    · subst n; exact False.elim (bad fh ok)
    exact findJump g pick (by omega : n<i-1) fh ok space bad
  refine ⟨q,i,x+j+k+l,pick,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro X Y Z W hx hy hz hw hs
    have fit : Fit J A a b c d T q X i Y Z W := by unfold Fit; omega
    exact g.run h fit yes (by omega) (by omega) (by omega) (by omega) (by omega)
  intro X Y Z W hx hy hz hw hs ok
  exact prev ⟨X,Y,Z,W,by unfold Fit; omega,ok⟩
termination_by i
decreasing_by omega

theorem Game.rise (g : Game z e J A a b c d L K T p)
    (pick : p q=1) (h : Fit J A a b c d T q x i j k l) (h' : Fit J A a b c d T q y n t w m)
    (yes : Win z e J A a b c d L K q x i j k l) (no : ¬Win z e J A a b c d L K q y n t w m) (lt : n<i) :
    Rise z e J A a b c d L K T p := by
  have hf := h'; unfold Fit at hf
  apply findJump g pick lt h yes (by omega)
  intro X Y Z W fit ok
  exact no (g.run fit h' ok (by omega) (by omega) (by omega) (by omega) (by omega))

theorem Game.either (g : Game z e J A a b c d L K T p) (kp : K>0)
    (sum : T+H=J+A+a+b+c+d) (pick : p q=1)
    (h : Fit J A a b c d T q x i j k l) (h' : Fit J A a b c d T q y n t w m)
    (yes : Win z e J A a b c d L K q x i j k l) (no : ¬Win z e J A a b c d L K q y n t w m) :
    Rise z e J A a b c d L K T p ∨ Rise e z J A a b c d K L H (rev J p) := by
  by_cases lt : n<i
  · exact .inl (g.rise pick h h' yes no lt)
  have ne : i ≠ n := by
    intro eq; exact no (g.run h h' yes (by omega) (by omega) (by omega) (by omega) (by omega))
  have hf := h; have hf' := h'; unfold Fit at hf hf'
  have revpick : rev J p (J-q)=1 := by unfold rev; rw [show J-(J-q)=q by omega]; exact pick
  right
  apply (g.flip kp sum).rise revpick (h.flip sum) (h'.flip sum) (yes.flip h) _ (by omega)
  intro ok
  have r := ok.flip (h'.flip sum)
  rw [show J-(J-q)=q by omega,show A-(A-y)=y by omega,show a-(a-n)=n by omega,
    show b-(b-t)=t by omega,show c-(c-w)=w by omega,show d-(d-m)=m by omega] at r
  exact no r
#print axioms Game.either
