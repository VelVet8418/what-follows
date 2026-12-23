import StrictNegative
import StrictExtreme
import StrictPositive
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

theorem SFin.extreme (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (hb : b>K) (he : e ≥ K) :
    q=J ∧ a-u+min e c ≤ K := by
  obtain ⟨yes,bad⟩ := s.exchange g
  by_cases eq : q=J
  · rw [eq,Nat.sub_self] at yes bad
    exact ⟨eq,extremeZero yes bad s.jump.ua g.Aa s.hu he hb⟩
  have := s.jump.jq; have := s.terminal
  exact False.elim (extremeClash g s hb he (by omega)
    (extremeFacts yes bad s.jump.ua g.Aa (by omega) he hb g.cp (by omega)))

theorem SFin.capacity (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (eq : q=J) (cap : a-u+min e c ≤ K) :
    b>L ∧ A>u+L ∧ A+min e c > u+L+K := by
  subst q
  have := s.hu; have := g.Aa; have := s.jump.ua; have := s.jump.sum
  have big : b>L := by
    apply Classical.byContradiction; intro bad
    let k := min c (L-b)
    have le : k ≤ c ∧ b+k ≤ L := by unfold k; omega
    have ok : Win z e J A a b c L K J u (L-b-k) b k := by
      constructor <;> unfold Low <;> omega
    exact s.lower g (.inr rfl) (by omega) (by unfold Fit; omega) ok
  let x := min A (u+L)
  have xle : x≤A ∧ x≤u+L ∧ u≤x ∧ (x=A ∨ x=u+L) := by unfold x; omega
  have bad : ¬Win z e J A a b c L K J x 0 (u+L-x) 0 :=
    s.lower g (.inr rfl) (by omega) (by unfold Fit; omega)
  have no : ¬Low K e (J-J) (A-x) (a-0) (b-(u+L-x)) (c-0) :=
    fun ok => bad ⟨by unfold Low; omega, ok⟩
  unfold Low at no
  omega

theorem diffRole (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : TFin z e J A b a c L K T p v t G) : False := by
  rcases Nat.lt_trichotomy q v with h|h|h
  · exact negative g s r h
  · subst v; exact g.ab (s.jump.pick.symm.trans r.jump.pick)
  exact positive g s r h
#print axioms SFin.capacity
#print axioms diffRole
