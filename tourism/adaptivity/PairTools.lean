import ScheduleTools
import Peaks

/-!
# Bounds for two-column completions

A nominated pair has maximal sum whenever the other entries are bounded
by both members of that pair.
-/

namespace Transfers

variable {m : Nat}

/-- A cap on the two largest entries is a cap on every distinct pair. -/
theorem below_pair {x : Row m} {u : Int} {a i : Fin m} (_ne : a ≠ i)
    (cap : (↑(x i + x a) : Int) ≤ u)
    (small : ∀ k, k ≠ i → k ≠ a → x k ≤ min (x i) (x a)) : ¬ Above x u := by
  rintro ⟨p, q, pq, pass⟩
  have via_i : ∀ k, k ≠ i → x k ≤ x a := by
    intro k ki
    by_cases ka : k = a
    · exact Nat.le_of_eq (congrArg x ka)
    · exact Nat.le_trans (small k ki ka) (Nat.min_le_right ..)
  have via_a : ∀ k, k ≠ a → x k ≤ x i := by
    intro k ka
    by_cases ki : k = i
    · exact Nat.le_of_eq (congrArg x ki)
    · exact Nat.le_trans (small k ki ka) (Nat.min_le_left ..)
  by_cases pi : p = i
  · subst p
    have := via_i q (Ne.symm pq)
    omega
  by_cases qa : q = a
  · subst q
    have := via_a p pq
    omega
  have := via_i p pi
  have := via_a q qa
  omega

/-- Fill the two as yet unrevealed positions. The prescribed sum concerns
only the variable columns. All other entries keep their original values. -/
theorem fill_pair {c z r : Row m} {R s t : Nat} {B U : List (Fin m)} {p q : Fin m}
    (hz : Feasible c R z) (nd : B.Nodup) (perm : (p :: q :: U).Perm B)
    (off : ∀ k, k ∉ B → r k = z k) (fit : ∀ k ∈ U, r k ≤ c k)
    (sp : s ≤ c p) (tq : t ≤ c q)
    (sum : (B.map z).sum = s + t + (U.map r).sum) :
    ∃ x, Feasible c R x ∧ x p = s ∧ x q = t ∧
      (∀ k, k ≠ p → k ≠ q → x k = r k) := by
  have pd := perm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at pd
  let x : Row m := fun k => if k = p then s else if k = q then t else r k
  have xp : x p = s := by simp [x]
  have xq : x q = t := by simp [x, Ne.symm pd.1.1]
  have away : ∀ k, k ≠ p → k ≠ q → x k = r k := by
    intro k kp kq
    simp [x, kp, kq]
  have outside : ∀ k, k ∉ B → x k = z k := by
    intro k hk
    have hk' := hk
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at hk'
    exact (away k hk'.1 hk'.2.1).trans (off k hk)
  have fixed : ∀ k ∈ U, x k = r k := by
    intro k hk
    exact away k (fun e => pd.1.2 (e ▸ hk)) (fun e => pd.2.1 (e ▸ hk))
  refine ⟨x, ⟨?_, ?_⟩, xp, xq, away⟩
  · intro k
    by_cases hk : k ∈ B
    · rcases List.mem_cons.mp (perm.mem_iff.mpr hk) with rfl | hk'
      · exact xp ▸ sp
      rcases List.mem_cons.mp hk' with rfl | hu
      · exact xq ▸ tq
      · rw [fixed k hu]
        exact fit k hu
    · rw [outside k hk]
      exact hz.1 k
  · apply Eq.trans _ hz.2
    apply total_eq_of_partial_sum nd outside
    rw [← (perm.map x).sum_nat, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, xp, xq, List.map_congr_left fixed, ← Nat.add_assoc, sum]

#print axioms below_pair
#print axioms fill_pair

end Transfers
