import Joint
import Selection
import Solo
import TreeFacts
import Witness

/-!
# The adaptive gap for two peak columns

For any depth bound d at least two, the d+2 largest capacities suffice
as a fixed list whenever that many columns exist. No optimality of the
prefix is assumed.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R F D d : Nat} {u v : Int} {E : List (Fin m)}

theorem large_sufficient (large : Large c E d) (ok : AdaptiveAtMost c R (vote c u v) d) :
    Sufficient c R (vote c u v) E := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨R', u', v', z, i, j, a, ok', jump, cases⟩ := orient large ok miss
  rcases cases with ⟨h, both⟩ | ⟨p, q, otherPass⟩
  · exact joint_impossible large ok' jump both
  · exact Solo.solo_impossible large ok' jump otherPass

/-- The fixed list is exhibited without taking either minimum. -/
theorem fixed_from_adaptive (ok : AdaptiveAtMost c R (vote c u v) d) :
    ∃ q, Sufficient c R (vote c u v) q ∧ q.length ≤ d + 2 := by
  by_cases small : d ≤ 1
  · obtain ⟨q, works, len⟩ := depth_one ok small
    exact ⟨q, works, by omega⟩
  by_cases enough : d + 2 ≤ m
  · have large := largestColumns_large c (show 2 ≤ d by omega) enough
    exact ⟨_, large_sufficient large ok, Nat.le_of_eq large.len⟩
  · refine ⟨List.finRange m, ?_, by rw [List.length_finRange]; omega⟩
    intro x y _ _ same
    exact congrArg _ (funext fun k => same k (List.mem_finRange k))

theorem two_peak_gap (hf : Minimum c R (vote c u v) F)
    (ha : AdaptiveMinimum c R (vote c u v) D) : D ≤ F ∧ F - D ≤ 2 := by
  obtain ⟨q, works, len⟩ := fixed_from_adaptive ha.1
  have := hf.1 q works
  exact ⟨adaptive_le_fixed ha hf, by omega⟩

/-- Both minima exist for the positive-capacity model. -/
theorem two_peak_optima (c : Row m) (R : Nat) (u v : Int) (pos : ∀ i, 0 < c i) :
    ∃ F D, Minimum c R (vote c u v) F ∧ AdaptiveMinimum c R (vote c u v) D ∧
      D ≤ F ∧ F - D ≤ 2 := by
  have hf := fixed_list_minimum (R := R) (f := vote c u v) pos
  obtain ⟨D, ha⟩ := adaptive_minimum_exists c R (vote c u v)
  exact ⟨_, D, hf, ha, two_peak_gap hf ha⟩

#print axioms large_sufficient
#print axioms fixed_from_adaptive
#print axioms two_peak_gap
#print axioms two_peak_optima

end Transfers
