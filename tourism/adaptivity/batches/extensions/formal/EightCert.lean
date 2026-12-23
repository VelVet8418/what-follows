import FourExact
import EightExact
import SparseCert

/-!
# The missing fifth optimum in both eight-column families

Both families have maximum certificate cost three. A single passing
row with three entries of size at least two proves tightness throughout.
-/
namespace Transfers

namespace Four

theorem certificates (p : Rise) (t z n : Nat) :
    CertificatesAtMost (cap p t z) (17+p.sum+t) (result p t z) n ↔ 3 ≤ n := by
  let w := row 8 7 0 0 2 0 0 0
  obtain ⟨feasible,yes⟩ := accepted (x := w) p t z List.mem_cons_self
  have sparse : SparseCert.Sparse (cap p t z) (17+p.sum+t) (result p t z) 3 := by
    unfold result
    exact SparseCert.whole (by omega)
  refine SparseCert.exact_cost (A := [0,1,4]) (Z := [2,3,5]) sparse feasible yes
    (by decide) rfl ?_ (by decide) (by decide) ?_ n
  · intro i hi
    have base : 2 ≤ w i := by
      simp at hi
      rcases hi with h|h|h <;> rw [h] <;> decide
    exact Nat.le_trans base (Nat.le_add_right _ _)
  · intro j hj
    refine ⟨?_,positive p t z j⟩
    have chosen : pick w = 1 := by decide
    simp at hj
    rcases hj with e|e|e <;> subst j <;> simp [grow,lift,add,gain,chosen] <;> rfl

#print axioms certificates

end Four

namespace Eight

theorem certificates (t z n : Nat) :
    CertificatesAtMost (cap t z) (13+2*t+z) (result t z) n ↔ 3 ≤ n := by
  let w := Four.row 0 0 5 6 0 0 2 0
  obtain ⟨feasible,yes⟩ := accepted (x := w) t z List.mem_cons_self
  have sparse : SparseCert.Sparse (cap t z) (13+2*t+z) (result t z) 3 := by
    unfold result
    exact SparseCert.whole (by omega)
  refine SparseCert.exact_cost (A := [2,3,6]) (Z := [0,1,4]) sparse feasible yes
    (by decide) rfl ?_ (by decide) (by decide) ?_ n
  · intro i hi
    have base : 2 ≤ w i := by
      simp at hi
      rcases hi with h|h|h <;> rw [h] <;> decide
    unfold lift stretch
    omega
  · intro j hj
    refine ⟨?_,positive_capacity t z j⟩
    have facts : w j = 0 ∧ gain w j = 0 ∧ bonus w j = 0 := by
      simp at hj
      rcases hj with h|h|h <;> rw [h] <;> decide
    simp [lift,stretch,facts]

#print axioms certificates

end Eight
end Transfers
