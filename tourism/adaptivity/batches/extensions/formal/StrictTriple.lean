import StrictDouble
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem TFin.lower (g : Game z e J A a b c L K T H p) (s : TFin z e J A a b c L K T p q u G) (r : TFin e z J A b a c K L H (rev J p) v t w)
    (low : i<u) (fit : Fit J A a b c T q x i j k) : ¬Win z e J A a b c L K q x i j k := by
  intro ok
  obtain ⟨v',w',h⟩ := s.jump.down g low fit ok
  rcases h.ends g.revGame with ⟨q',u',l⟩|⟨q',u',G',l⟩
  · exact diffRole g.revGame l r
  exact g.ab (l.reply.symm.trans r.reply)

theorem TFin.bound (g : Game z e J A a b c L K T H p) (s : TFin z e J A a b c L K T p q u G) (r : TFin e z J A b a c K L H (rev J p) v t w) : u+G<b := by
  have := s.jump.jq; have := s.jump.ua; have := s.jump.sum; have := s.jump.up
  have := s.jump.small g; have := s.third.1; have := r.third.1
  apply Classical.byContradiction; intro bad
  by_cases ge : u+G ≥ A
  · have ok : Win z e J A a b c L K q A (u+G-A) 0 0 := by
      constructor <;> unfold Low <;> omega
    exact s.lower g r (by omega) (by unfold Fit; omega) ok
  have ok : Win z e J A a b c L K q (u+G-b) 0 b 0 := by
    constructor <;> unfold Low <;> omega
  exact s.lower g r (by omega) (by unfold Fit; omega) ok

theorem doubleTriple (g : Game z e J A a b c L K T H p) (s : TFin z e J A a b c L K T p q u G) (r : TFin e z J A b a c K L H (rev J p) v t w) : False := by
  have := s.bound g r
  have := r.bound g.revGame.abSwap s.twice
  have := s.jump.jq; have := s.jump.sum; have := s.terminal
  have := r.jump.jq; have := r.jump.sum; have := r.terminal
  have := g.sum
  omega
#print axioms doubleTriple
