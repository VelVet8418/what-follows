import SevenGraphEnd

/-!
For seven positive sorted capacities and two rank-three tests, an inclusive
threshold equal to its row total suffices for a one-query adaptivity gap.
The implementation of voteN uses strict comparisons, hence the subtraction
by one in the hypotheses of tight_both and tight_gap.
-/
namespace Transfers.SevenTight
variable {R D B : Nat} {c : Row 7} {U V : Int}

/-- The other inclusive threshold is arbitrary. -/
theorem tight_bound (o : Ordered c) (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  exact (only_wide o tree loss).2.impossible

theorem tight_first (o : Ordered c)
    (tree : AdaptiveAtMost c R (voteN c 3 3 (↑R-1) V) D) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) (D+1) := by
  have h := tight_bound (R:=R) (D:=D) (V:=V+1) o
  unfold label at h
  rw [show V+1-1=V by omega] at h
  exact h tree

theorem tight_both (o : Ordered c) (tight : U = ↑R-1 ∨ V = ↑(total c-R)-1)
    (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  rcases tight with h|h
  · subst U
    exact tight_first o tree
  subst V
  by_cases bound : R ≤ total c
  · have balance := Nat.add_sub_of_le bound
    exact (reverse_two_batch balance).mpr (tight_first o (Six.dual balance tree))
  apply Six.nothing
  intro x hx _
  have le : total x ≤ total c := Six.sum_mono x c _ (fun i _ => hx.1 i)
  have := hx.2
  omega

theorem tight_gap (o : Ordered c) (tight : U = ↑R-1 ∨ V = ↑(total c-R)-1)
    (tree : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (batch : TwoBatchMinimum c R (voteN c 3 3 U V) B) : B ≤ D+1 :=
  batch.2 _ (tight_both o tight tree.1)

#print axioms tight_bound
#print axioms tight_both
#print axioms tight_gap
end Transfers.SevenTight
