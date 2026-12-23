import StrictLeft
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

structure SFin (z e J A a b c L K T : Nat) (p : Nat → Nat) (q u : Nat) : Prop where
  jump : Jump z e J A a b c L K T p q u L
  hz : z ≥ L
  hq : q ≥ L
  hu : u > L
  terminal : q=J ∨ u=L+1

structure TFin (z e J A a b c L K T : Nat) (p : Nat → Nat) (q u G : Nat) : Prop where
  jump : Jump z e J A a b c L K T p q u G
  third : Third e J A a b c K q u G
  terminal : q=0 ∨ u=a

def HasS (z e J A a b c L K T : Nat) (p : Nat → Nat) :=
  ∃ q u, SFin z e J A a b c L K T p q u
def HasT (z e J A a b c L K T : Nat) (p : Nat → Nat) :=
  ∃ q u G, TFin z e J A a b c L K T p q u G

theorem Jump.strongEnd (g : Game z e J A a b c L K T H p) {q u G : Nat} (h : Jump z e J A a b c L K T p q u G) (s : Strong z L q u G) :
    HasS z e J A a b c L K T p := by
  have := h.jq
  by_cases stop : q=J ∨ u=L+1
  · obtain ⟨rfl,hz,hq,hu⟩ := s
    exact ⟨q,u,h,hz,hq,hu,stop⟩
  have hu : u > L+1 := by unfold Strong at s; omega
  have step := h.right g s (by omega) hu
  exact step.strongEnd g (by unfold Strong at *; omega)
termination_by J-q
decreasing_by omega

theorem Jump.ends (g : Game z e J A a b c L K T H p) {q u G : Nat} (h : Jump z e J A a b c L K T p q u G) :
    HasS z e J A a b c L K T p ∨ HasT z e J A a b c L K T p := by
  rcases h.classify g with s|s
  · exact .inl (h.strongEnd g s)
  have := h.ua
  by_cases stop : q=0 ∨ u=a
  · exact .inr ⟨q,u,G,h,s,stop⟩
  exact (h.left g s (by omega) (by omega)).ends g
termination_by q
decreasing_by omega

theorem SFin.reply (s : SFin z e J A a b c L K T p q u) : p (min J (T-(2*L+1)))=a := by
  have := s.jump.jq; have := s.jump.sum; have := s.terminal; have := s.hu
  rw [show min J (T-(2*L+1))=q by omega]
  exact s.jump.pick

theorem TFin.reply (s : TFin z e J A a b c L K T p q u G) : p (J+e-K)=a := by
  have := s.jump.jq; have := s.jump.ua; have := s.terminal; have := s.third.1
  rw [show J+e-K=q by omega]
  exact s.jump.pick

theorem SFin.bcSwap (s : SFin z e J A a b c L K T p q u) :
    SFin z e J A a c b L K T p q u := ⟨s.jump.bcSwap,s.hz,s.hq,s.hu,s.terminal⟩
theorem TFin.bcSwap (s : TFin z e J A a b c L K T p q u G) :
    TFin z e J A a c b L K T p q u G :=
  ⟨s.jump.bcSwap,⟨s.third.1,s.third.2.1,s.third.2.2.2,s.third.2.2.1⟩,s.terminal⟩
#print axioms Jump.ends
