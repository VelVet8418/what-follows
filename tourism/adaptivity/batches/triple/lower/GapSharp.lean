import GapExact
import TriBound

/-!
# Two extra questions are sharp at common rank three

The general upper bound and the present construction use the same
feasibility, decision-tree and two-batch definitions.
-/
namespace Transfers.Gap

def Upper (m r gap : Nat) : Prop :=
  ∀ (c : Row m) (R D B : Nat) (u v : Int), (∀ i, 0 < c i) →
    AdaptiveMinimum c R (voteN c r r u v) D →
    TwoBatchMinimum c R (voteN c r r u v) B → B ≤ D + gap

/-- Every dimension in range forces any uniform upper bound to allow
at least rank minus one extra questions. -/
theorem unavoidable {m r gap : Nat} (rank : 3 ≤ r) (room : 4 * r - 2 ≤ m)
    (upper : Upper m r gap) : r - 1 ≤ gap := by
  obtain ⟨c,_,pos,seq,batch,_⟩ := every_dimension rank room
  have := upper c _ _ _ _ _ pos seq batch
  omega

/-- The exact uniform additive bound for rank three in dimension m ≥ 10. -/
theorem sharp_three {m : Nat} (enough : 10 ≤ m) :
    Upper m 3 2 ∧ ∀ gap, Upper m 3 gap → 2 ≤ gap := by
  constructor
  · intro c R D B u v pos seq batch
    exact (three_peak_two_batch_gap pos seq batch).2
  · intro gap upper
    exact unavoidable (r := 3) (by decide) enough upper

#print axioms unavoidable
#print axioms sharp_three

end Transfers.Gap
