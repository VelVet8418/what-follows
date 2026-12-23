import StrictUni
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

theorem Jump.retag {p' : Nat → Nat} (h : Jump z e J A a b c L K T p q u G) (hp : p' q = p q) :
    Jump z e J A a b c L K T p' q u G :=
  ⟨hp.trans h.pick,h.jq,h.up,h.ua,h.sum,h.room,h.pass,h.fail⟩

theorem SFin.twice (s : SFin z e J A a b c L K T p q u) : SFin z e J A a b c L K T (rev J (rev J p)) q u := by
  have := s.jump.jq
  exact ⟨s.jump.retag (by unfold rev; rw [show J-(J-q)=q by omega]),s.hz,s.hq,s.hu,s.terminal⟩
theorem TFin.twice (s : TFin z e J A a b c L K T p q u G) :
    TFin z e J A a b c L K T (rev J (rev J p)) q u G := by
  have := s.jump.jq
  exact ⟨s.jump.retag (by unfold rev; rw [show J-(J-q)=q by omega]),s.third,s.terminal⟩

theorem doubleStrong (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : SFin e z J A b a c K L H (rev J p) t v) :
    (p J=a ∧ p 0=b) ∧ (∀ x n G, ¬Uni z e J A a b c L K T n x G) := by
  have := s.hu; have := s.jump.ua; have := r.hu; have := r.jump.ua
  obtain ⟨eq,cap⟩ := s.extreme g (by omega) r.hz
  obtain ⟨eq',cap'⟩ := r.extreme g.revGame.abSwap (by omega) s.hz
  subst q t
  have pick : p 0=b := by simpa only [rev,Nat.sub_self] using r.jump.pick
  refine ⟨⟨s.jump.pick,pick⟩,?_⟩
  intro x n G h
  obtain ⟨bl,al,ac⟩ := s.capacity g rfl cap
  obtain ⟨ak,ak',ac'⟩ := r.capacity g.revGame.abSwap rfl cap'
  have := g.sum; have := s.jump.sum; have := r.jump.sum
  have ja : J>a := by omega
  have jb : J>b := by omega
  let w := a+b+c-G
  have sum : G+w=a+b+c := by have := h.room; unfold w; omega
  have other := h.dual g sum
  obtain ⟨big,lo⟩ := h.large g s
  obtain ⟨big',lo'⟩ := other.large g.revGame.abSwap r
  have no : ¬(n<L ∧ n≤w) := fun k => h.shift g r ja (by omega) (by omega) big k.1 (by omega)
  have no' : ¬(J-n<K ∧ J-n≤G) := fun k =>
    other.shift g.revGame.abSwap s.twice jb (by omega) (by omega) big' k.1 (by omega)
  have := h.jq; have := h.xa; have := h.sum; have := other.sum
  omega
#print axioms doubleStrong
