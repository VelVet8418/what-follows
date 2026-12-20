import BatchPrefix
import HigherShort

/-!
# Proof targets for the long-prefix case

These propositions specify the boundary case and its application.
Caps u and v are strict. The minimum prefix is taken in the supplied
nonincreasing order, with arbitrary tie breaking.
-/

namespace Transfers.Higher.Community

/-- The prefix bound forces any such upper bound d to be optimal. -/
def ExactBudget : Prop :=
  ∀ {m : Nat} (c : Row m) (R h k d P : Nat) (u v : Int) (order : List (Fin m)),
    (∀ i, 0 < c i) → 2 ≤ h → 2 ≤ k →
    order.Perm (List.finRange m) → order.Pairwise (fun a b => c b ≤ c a) →
    AdaptiveAtMost c R (voteN c h k u v) d →
    PrefixMinimum c R (voteN c h k u v) order P →
    d + max h k ≤ P →
    P = d + max h k ∧ AdaptiveMinimum c R (voteN c h k u v) d

/-- First ask E except b. One of b and p then suffices on each first transcript. -/
def OneOmission : Prop :=
  ∀ {m : Nat} (c : Row m) (R h k D P : Nat) (u v : Int) (order : List (Fin m)),
    (∀ i, 0 < c i) → R ≤ total c → 2 ≤ h → h < m → 2 ≤ k → k < m →
    order.Perm (List.finRange m) → order.Pairwise (fun a b => c b ≤ c a) →
    AdaptiveMinimum c R (voteN c h k u v) D →
    PrefixMinimum c R (voteN c h k u v) order P →
    P = D + max h k → h + k ≤ P →
    ∃ E p L b, order = E ++ p :: L ∧ E.length + 1 = P ∧ L ≠ [] ∧
      b ∈ E.take (h + k - 1) ∧ BatchChoice c R (voteN c h k u v) E p b

/-- The upper bound for the full range of ranks and feasible margins. -/
def TwoBatchBound : Prop :=
  ∀ {m : Nat} (c : Row m) (R h k D : Nat) (u v : Int),
    (∀ i, 0 < c i) → R ≤ total c → 2 ≤ h → h < m → 2 ≤ k → k < m →
    AdaptiveMinimum c R (voteN c h k u v) D →
    TwoBatchAtMost c R (voteN c h k u v) (D + max h k - 1)

/-- This implication can be proved independently of the boundary argument. -/
def FromBoundary : Prop := OneOmission → TwoBatchBound

#check ExactBudget
#check OneOmission
#check TwoBatchBound
#check FromBoundary
#check Transfers.prefix_sufficient_of_order
#check Transfers.rank_optima
#check Transfers.short_prefix_gap
#check Transfers.BatchChoice.cost
#check Transfers.two_batch_of_sufficient
#check Transfers.TwoBatchAtMost.mono

end Transfers.Higher.Community
