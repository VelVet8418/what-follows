import MassTools

/-!
# A common allocation on two sets

This module states a proof target from Section 5 of LONG_PREFIX.md.
One row on the union gives both allocations the same value on each
shared column. The target permits empty or identical lists.
-/

namespace Transfers.Higher.Community

def CommonAllocation : Prop :=
  ∀ {m : Nat} (c : Row m) (A B : List (Fin m)) (t N : Nat),
    A.Nodup → B.Nodup → A.length = B.length →
    (∀ i ∈ A ++ B, t ≤ c i) →
    A.length * t ≤ N → N ≤ (A.map c).sum → N ≤ (B.map c).sum →
    ∃ x : Row m, (A.map x).sum = N ∧ (B.map x).sum = N ∧
      ∀ i ∈ A ++ B, t ≤ x i ∧ x i ≤ c i

#check CommonAllocation
#check Transfers.allocate_bounded
#check Transfers.mass_sum_le
#check List.filter_append_perm

end Transfers.Higher.Community
