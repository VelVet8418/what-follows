import TriPlan

/-!
# Two batches for rank-three peaks

With positive integral capacities, arbitrary integral caps and any
nonincreasing order, two batches suffice within two extra queries of
the minimum worst-case cost of a sequential decision tree.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R d D F B P : Nat} {u v : Int}
  {order : List (Fin m)}

/-- When the shortest sufficient prefix has length at least six and
    the tree saves at least three queries, omit a column among the first
    five and finish by querying that column or the end of the prefix. -/
theorem three_peak_boundary (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d)
    (prefixMin : PrefixMinimum c R (voteN c 3 3 u v) order P)
    (long : 6 ≤ P) (short : d + 3 ≤ P) :
    P = d + 3 ∧ AdaptiveMinimum c R (voteN c 3 3 u v) d ∧
      ThreePeakBoundaryPlan c R (voteN c 3 3 u v) order d := by
  have le := prefixMin.2 _ (Triple.fixed_prefix pos perm sorted ok)
  refine ⟨by omega, ⟨ok, ?_⟩, Triple.plan_of_missing pos perm sorted ok (by omega) ?_⟩
  · intro n hn
    have := prefixMin.2 _ (Triple.fixed_prefix pos perm sorted hn)
    omega
  · intro works
    have := prefixMin.2 _ works
    omega

/-- An arbitrary upper bound d on adaptive cost gives a two-batch
    strategy with cost at most d+2. -/
theorem three_peak_from_adaptive (pos : ∀ t, 0 < c t)
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d) :
    TwoBatchAtMost c R (voteN c 3 3 u v) (d + 2) := by
  by_cases small : d ≤ 2
  · exact (depth_two ok small).mono (by omega)
  obtain ⟨order,perm,sorted⟩ := Batch.sorted_exists c
  by_cases works : Sufficient c R (voteN c 3 3 u v) (order.take (d + 2))
  · exact (two_batch_of_sufficient works).mono (by rw [List.length_take]; omega)
  exact (Triple.plan_of_missing pos perm sorted ok (by omega) works).cost

theorem three_peak_two_batch_gap (pos : ∀ t, 0 < c t)
    (ha : AdaptiveMinimum c R (voteN c 3 3 u v) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 u v) B) :
    D ≤ B ∧ B ≤ D + 2 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (three_peak_from_adaptive pos ha.1)⟩

/-- Simultaneous existence and comparison of the three optima. -/
theorem three_peak_two_batch_optima (c : Row m) (R : Nat) (u v : Int) (pos : ∀ t, 0 < c t) :
    ∃ D B F, AdaptiveMinimum c R (voteN c 3 3 u v) D ∧
      TwoBatchMinimum c R (voteN c 3 3 u v) B ∧ Minimum c R (voteN c 3 3 u v) F ∧
      D ≤ B ∧ B ≤ F ∧ B ≤ D + 2 ∧ F ≤ D + 3 := by
  obtain ⟨D,ha⟩ := adaptive_minimum_exists c R (voteN c 3 3 u v)
  obtain ⟨B,hb⟩ := two_batch_minimum_exists c R (voteN c 3 3 u v)
  have hf := fixed_list_minimum (R := R) (f := voteN c 3 3 u v) pos
  obtain ⟨order,perm,sorted⟩ := Batch.sorted_exists c
  have bound := hf.1 _ (Triple.fixed_prefix pos perm sorted ha.1)
  rw [List.length_take] at bound
  obtain ⟨ab,bf⟩ := two_batch_between ha hb hf
  exact ⟨D,B,_,ha,hb,hf,ab,bf,(three_peak_two_batch_gap pos ha hb).2,by omega⟩

#print axioms three_peak_boundary
#print axioms three_peak_from_adaptive
#print axioms three_peak_two_batch_gap
#print axioms three_peak_two_batch_optima

end Transfers
