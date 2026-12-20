import BatchPrefix
import BDelta
import BCommon

/-!
# Two batches cost at most one extra query

The model uses nonnegative integer rows of a fixed total, positive
integer column capacities and arbitrary integer caps. Empty and
repeated query lists are allowed, and ties in the capacity order may
be resolved arbitrarily.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R d D F B P : Nat} {u v : Int}
  {order : List (Fin m)}

namespace Batch

theorem derive (c : Row m) (d : Nat) : Derivation c d := by
  intro R u v E p L s
  have bounds : Bounds c R u v E p L :=
    ⟨fun n => k_le_t s n, fun n => j_le_k s n,
      fun n n' => fixed_unique s n n', fun n n' => mobile_unique s n n'⟩
  exact ⟨bounds, fun bd jump hw tr pass => normalize s bd jump hw tr pass,
    fun bd jump ha hh ah zero pass => normalize_overlap s bd jump ha hh ah zero pass,
    fun n => small_tail s bounds n, fun n n' => common_pair s bounds n n'⟩

end Batch

/-- In the only nontrivial prefix case there are two distinct choices
    of the omitted column. On each resulting branch one more column
    suffices, either that omitted column or the boundary column. -/
theorem two_batch_boundary (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (vote c u v) d)
    (prefixMin : PrefixMinimum c R (vote c u v) order P)
    (long : 5 ≤ P) (short : d + 2 ≤ P) :
    P = d + 2 ∧ AdaptiveMinimum c R (vote c u v) d ∧
      BoundaryPlan c R (vote c u v) order d :=
  Batch.tight_case (Batch.derive c d) pos perm sorted ok prefixMin long short

/-- Every depth bound yields a two-batch plan of cost at most d+1. -/
theorem two_batch_from_adaptive (pos : ∀ t, 0 < c t)
    (ok : AdaptiveAtMost c R (vote c u v) d) :
    TwoBatchAtMost c R (vote c u v) (d + 1) :=
  Batch.upper (Batch.derive c d) pos ok

theorem two_batch_gap (pos : ∀ t, 0 < c t)
    (ha : AdaptiveMinimum c R (vote c u v) D)
    (hb : TwoBatchMinimum c R (vote c u v) B) :
    D ≤ B ∧ B ≤ D + 1 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1), hb.2 _ (two_batch_from_adaptive pos ha.1)⟩

/-- Both strategies and a fixed optimum exist on the same instance. -/
theorem two_batch_optima (c : Row m) (R : Nat) (u v : Int) (pos : ∀ t, 0 < c t) :
    ∃ D B F, AdaptiveMinimum c R (vote c u v) D ∧
      TwoBatchMinimum c R (vote c u v) B ∧ Minimum c R (vote c u v) F ∧
      D ≤ B ∧ B ≤ F ∧ B ≤ D + 1 ∧ F ≤ D + 2 := by
  obtain ⟨D, ha⟩ := adaptive_minimum_exists c R (vote c u v)
  obtain ⟨B, hb⟩ := two_batch_minimum_exists c R (vote c u v)
  have hf := fixed_list_minimum (R := R) (f := vote c u v) pos
  obtain ⟨order, perm, sorted⟩ := Batch.sorted_exists c
  have bound := hf.1 _ (Batch.fixed_prefix pos perm sorted ha.1)
  rw [List.length_take] at bound
  obtain ⟨ab, bf⟩ := two_batch_between ha hb hf
  exact ⟨D, B, _, ha, hb, hf, ab, bf, (two_batch_gap pos ha hb).2, by omega⟩

#print axioms Batch.derive
#print axioms two_batch_boundary
#print axioms two_batch_from_adaptive
#print axioms two_batch_gap
#print axioms two_batch_optima

end Transfers
