import StrictCapacity
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

structure Uni (z e J A a b c L K T q x G : Nat) : Prop where
  jq : q ≤ J
  xa : x ≤ A
  room : G ≤ a+b+c
  sum : T=q+x+G
  pass : ∀ {i j k}, i ≤ a → j ≤ b → k ≤ c → i+j+k=G → Win z e J A a b c L K q x i j k

theorem Uni.dual (g : Game z e J A a b c L K T H p) (h : Uni z e J A a b c L K T q x G) (s : G+w=a+b+c) :
    Uni e z J A b a c K L H (J-q) (A-x) w := by
  have := g.sum; have := h.sum; have := h.jq; have := h.xa
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro j i k hj hi hk sum
  have ok := (h.pass (i := a-i) (j := b-j) (k := c-k) (by omega) (by omega) (by omega) (by omega))
  have r := (ok.revWin (T := T) (by unfold Fit; omega)).ab
  rw [show b-(b-j)=j by omega, show a-(a-i)=i by omega, show c-(c-k)=k by omega] at r
  exact r

theorem Low.moveQX (h : Low L z q x i j k) (s : t+d ≤ q+x) (s' : min t d ≤ min q x) :
    Low L z t d i j k := by unfold Low at *; omega

theorem Uni.large (g : Game z e J A a b c L K T H p) (h : Uni z e J A a b c L K T q x G) (s : SFin z e J A a b c L K T p J u) :
    G>L ∧ (x≥L → q<L) := by
  have := s.jump.sum; have := h.sum; have := h.jq; have := h.xa; have := s.hu
  have big : G>L := by
    apply Classical.byContradiction; intro bad
    obtain ⟨i,j,k,ai,bj,ck,sum⟩ := distribute h.room
    have old := (h.pass ai bj ck sum).2
    have yes : Win z e J A a b c L K J (x-(J-q)) i j k :=
      ⟨by unfold Low; omega,old.moveQX (by omega) (by omega)⟩
    exact s.lower g (.inr rfl) (by omega) (by unfold Fit; omega) yes
  refine ⟨big,?_⟩
  intro hx
  have := g.lp; have := g.ap; have := g.bp; have := h.room; have := s.hz
  obtain ⟨i,j,k,ai,bj,ck,sum⟩ := distribute (show G-2 ≤ (a-1)+(b-1)+c by omega)
  have ok := (h.pass (i := i+1) (j := j+1) (by omega) (by omega) ck (by omega)).1
  unfold Low at ok; omega

theorem Low.moveQI (h : Low L z q x i j k) (s : t+d ≤ q+i) (s' : min t d ≤ min q i) :
    Low L z t x d j k := by unfold Low at *; omega

theorem Uni.shift (g : Game z e J A a b c L K T H p) (h : Uni z e J A a b c L K T q x G)
    (r : SFin e z J A b a c K L H (rev J p) J v)
    (ja : J>a) (al : a>L) (beta : b-v ≤ L) (big : G>L) (small : q<L)
    (room : G+q ≤ a+b+c) : False := by
  have := r.jump.ua; have := r.hu
  obtain ⟨i,j,k,ai,bj,ck,sum⟩ := distribute (show G-(b-v+1) ≤ (a-q)+(b-(b-v+1))+c by omega)
  let n := j+(b-v+1)
  have le : n ≤ b ∧ n > b-v ∧ i+n+k=G := by unfold n; omega
  have ok := h.pass (i := i) (j := n) (by omega) (by omega) ck (by omega)
  have yes : Win z e J A a b c L K 0 x (i+q) n k :=
    ⟨ok.1.moveQI (by omega) (by omega),ok.2.moveQI (by omega) (by omega)⟩
  have := h.xa; have := h.sum
  have fit : Fit J A a b c T 0 x (i+q) n k := by unfold Fit; omega
  exact r.lower g.revGame.abSwap (.inr rfl) (by omega) (fit.revFit g.sum).ab (yes.revWin fit).ab
#print axioms Uni.shift
