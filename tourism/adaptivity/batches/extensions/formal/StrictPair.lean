import StrictLower
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem Low.moveQK (h : Low L z q x i j k)
    (s : t+d ≤ q+k) (s' : min t d ≤ min q k) : Low L z t x i j d := by
  unfold Low at *; omega

theorem sameRow (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : TFin e z J A b a c K L H (rev J p) v t G) : False := by
  have := s.hz; have := s.hq; have := s.hu; have := s.jump.ua; have := s.jump.sum
  have := s.jump.jq; have := g.Aa; have := g.Ab; have := g.Ac; have := g.lp; have := g.kp
  have := g.ab; have := g.ac; have := g.bc; have := g.bp; have := g.cp
  have := r.jump.jq; have := r.jump.sum; have := r.jump.ua; have := r.jump.up
  have := r.terminal; have h := r.third; unfold Third Big at h
  have := g.sum
  let w := q+L-c
  have eq : w+c=q+L := by unfold w; omega
  have ge : w ≥ L+1 := by omega
  have old := (s.jump.pass (Nat.zero_le A) (Nat.zero_le b) (k := L) (by omega) (by omega)).2
  have ok : Win z e J A a b c L K w 0 u 0 c := by
    exact ⟨by unfold Low; omega,old.moveQK (by omega) (by omega)⟩
  have bad : ¬Win z e J A a b c L K w 1 (u-1) 0 c := by
    intro yes; have l := yes.1; unfold Low at l; omega
  have bad' : ¬Win z e J A a b c L K w 0 u 1 (c-1) := by
    intro yes; have l := yes.1; unfold Low at l; omega
  have h₁ := g.cut (by unfold Fit; omega) (by unfold Fit; omega) ok bad
  have h₂ := g.cut (by unfold Fit; omega) (by unfold Fit; omega) ok bad'
  omega

theorem positiveBound (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : TFin z e J A b a c L K T p v t G) (pos : q>v) :
    t > q-v+L ∧ G<L := by
  have := s.hz; have := s.hq; have := s.hu; have := s.jump.ua; have := s.jump.sum
  have := s.jump.jq; have := g.Aa; have := g.Ab; have := g.Ac; have := g.lp; have := g.kp
  have := g.ab; have := g.ac; have := g.bc; have := g.bp; have := g.cp
  have := r.jump.jq; have := r.jump.sum; have := r.jump.ua; have := r.jump.up
  have := r.terminal; have h := r.third; unfold Third Big at h
  have off : e < K := by omega
  have first : t > q-v+L := by
    apply Classical.byContradiction; intro bad
    let j := t-(q-v)
    have le : j ≤ L ∧ t ≤ j+(q-v) ∧ j ≤ t := by unfold j; omega
    have yes : Win z e J A a b c L K q u (L-j) j 0 := by
      constructor <;> unfold Low <;> omega
    exact s.lower g (.inl off) (by omega) (by unfold Fit; omega) yes
  refine ⟨first,?_⟩
  apply Classical.byContradiction; intro bad
  by_cases large : G≥L+(q-v)+1
  · have yes := (r.jump.pass (x := G-(q-v)-1) (j := 1) (k := q-v)
      (by omega) (by omega) (by omega) (by omega)).1
    unfold Low at yes; omega
  have yes : Win z e J A a b c L K q L 0 u 0 := by
    constructor <;> unfold Low <;> omega
  exact s.lower g (.inl off) (by omega) (by unfold Fit; omega) yes
#print axioms sameRow
#print axioms positiveBound
