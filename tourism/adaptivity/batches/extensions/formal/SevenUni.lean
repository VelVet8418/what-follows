import SevenExtreme
import SevenLower
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T H q u G i j k x t f v w l : Nat} {p r : Nat → Nat}

structure Finish (z e J A a b c d L K T : Nat) (p : Nat → Nat) (u : Nat) : Prop where
  game : Game z e J A a b c d L K T p
  jump : Jump z e J A a b c d L K T J u L
  pick : p J = 1
  kp : 0<K

theorem Finish.info (s : Finish z e J A a b c d L K T p u) :
    z ≥ L ∧ J ≥ L ∧ u>L := by
  have g := s.game
  exact (s.jump.classify g.ha g.pb g.pc g.pd g.lp).2

theorem Finish.lower (s : Finish z e J A a b c d L K T p u)
    (lo : i<u) (fit : Fit J A a b c d T J x i j k l) :
    ¬Win z e J A a b c d L K J x i j k l := s.game.lower s.jump s.pick s.kp lo fit

theorem distribute (room : G ≤ a+b+c+d) : ∃ i j k l, i≤a ∧ j≤b ∧ k≤c ∧ l≤d ∧ i+j+k+l=G := by
  let i := min G a
  let j := min (G-i) b
  let k := min (G-i-j) c
  refine ⟨i,j,k,G-i-j-k,?_,?_,?_,?_,?_⟩ <;> simp only [i,j,k] <;> omega

theorem Low.ab (h : Low L z q x i j k l) : Low L z q x j i k l := by unfold Low at *; omega

theorem Fit.swap (h : Fit J A a b c d T q x i j k l) (sum : T+H=J+A+a+b+c+d) :
    Fit J A b a c d H (J-q) (A-x) (b-j) (a-i) (c-k) (d-l) := by unfold Fit at *; omega

theorem Win.swap (h : Win z e J A a b c d L K q x i j k l) (fit : Fit J A a b c d T q x i j k l) :
    Win e z J A b a c d K L (J-q) (A-x) (b-j) (a-i) (c-k) (d-l) := by
  unfold Fit at fit
  refine ⟨h.2.ab,?_⟩
  rw [show J-(J-q)=q by omega,show A-(A-x)=x by omega,show a-(a-i)=i by omega,
    show b-(b-j)=j by omega,show c-(c-k)=k by omega,show d-(d-l)=l by omega]
  exact h.1.ab

structure Uni (z e J A a b c d L K T q x G : Nat) : Prop where
  jq : q ≤ J
  xa : x ≤ A
  room : G ≤ a+b+c+d
  sum : T=q+x+G
  pass : ∀ {i j k l}, i ≤ a → j ≤ b → k ≤ c → l ≤ d → i+j+k+l=G → Win z e J A a b c d L K q x i j k l

theorem Uni.dual (h : Uni z e J A a b c d L K T q x G) (s : G+w=a+b+c+d)
    (total : T+H=J+A+a+b+c+d) : Uni e z J A b a c d K L H (J-q) (A-x) w := by
  have := h.sum; have := h.jq; have := h.xa
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro j i k l hj hi hk hl sum
  have ok := h.pass (i := a-i) (j := b-j) (k := c-k) (l := d-l) (by omega) (by omega) (by omega) (by omega) (by omega)
  have yes := ok.swap (T := T) (by unfold Fit; omega)
  rw [show b-(b-j)=j by omega, show a-(a-i)=i by omega, show c-(c-k)=k by omega,show d-(d-l)=l by omega] at yes
  exact yes

theorem Low.moveQX (h : Low L z q x i j k l) (s : t+v ≤ q+x) (s' : min t v ≤ min q x) :
    Low L z t v i j k l := by unfold Low at *; omega

theorem Uni.large (h : Uni z e J A a b c d L K T q x G) (s : Finish z e J A a b c d L K T p u) :
    G>L ∧ (x≥L → q<L) := by
  have := s.jump.sum; have := h.sum; have := h.jq; have := h.xa; have := s.info
  have big : G>L := by
    apply Classical.byContradiction; intro bad
    obtain ⟨i,j,k,l,ai,bj,ck,dl,sum⟩ := distribute h.room
    have old := (h.pass ai bj ck dl sum).2
    have yes : Win z e J A a b c d L K J (x-(J-q)) i j k l :=
      ⟨by unfold Low; omega,old.moveQX (by omega) (by omega)⟩
    exact s.lower (by omega) (by unfold Fit; omega) yes
  refine ⟨big,?_⟩
  intro hx
  have := s.game.lp; have := s.jump.ua; have := s.game.pb; have := h.room
  obtain ⟨i,j,k,l,ai,bj,ck,dl,sum⟩ := distribute (show G-2 ≤ (a-1)+(b-1)+c+d by omega)
  have ok := (h.pass (i := i+1) (j := j+1) (by omega) (by omega) ck dl (by omega)).1
  unfold Low at ok; omega

theorem Low.moveQI (h : Low L z q x i j k l) (s : t+v ≤ q+i) (s' : min t v ≤ min q i) :
    Low L z t x v j k l := by unfold Low at *; omega

theorem Uni.shift (h : Uni z e J A a b c d L K T q x G)
    (r' : Finish e z J A b a c d K L H r v)
    (total : T+H=J+A+a+b+c+d)
    (ja : J>a) (al : a>L) (beta : b-v ≤ L) (big : G>L) (small : q<L)
    (room : G+q ≤ a+b+c+d) : False := by
  have := r'.jump.ua; have := r'.info
  obtain ⟨i,j,k,l,ai,bj,ck,dl,sum⟩ := distribute (show G-(b-v+1) ≤ (a-q)+(b-(b-v+1))+c+d by omega)
  let n := j+(b-v+1)
  have le : n ≤ b ∧ n > b-v ∧ i+n+k+l=G := by unfold n; omega
  have ok := h.pass (i := i) (j := n) (by omega) (by omega) ck dl (by omega)
  have yes : Win z e J A a b c d L K 0 x (i+q) n k l :=
    ⟨ok.1.moveQI (by omega) (by omega),ok.2.moveQI (by omega) (by omega)⟩
  have := h.xa; have := h.sum
  have fit : Fit J A a b c d T 0 x (i+q) n k l := by unfold Fit; omega
  exact r'.lower (by omega) (fit.swap total) (yes.swap fit)

#print axioms Uni.shift
