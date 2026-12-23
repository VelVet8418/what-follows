import SevenSort
import SevenStrictThree

/-!
Seven unsorted columns, permitting zero capacities. Only an ordered positive
instance with two strict thresholds and minima (4,6) can witness a loss.
-/
namespace Transfers.Seven
open SevenTight
variable {R D B : Nat} {c : Row 7} {U V : Int}

theorem except_four (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D) (depth : D ≠ 4) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  by_cases large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V
  · exact tight large tree
  by_cases empty : ∃ i, c i = 0
  · exact zero empty tree
  have pos : ∀ i, 0 < c i := fun i => Nat.pos_of_ne_zero (fun e => empty ⟨i,e⟩)
  exact strict_except_four rfl pos (by omega) (by omega) tree depth

theorem gap_except_four (depth : D ≠ 4)
    (ha : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 U V) B) : D ≤ B ∧ B ≤ D+1 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (except_four ha.1 depth)⟩

structure StrictLoss (c : Row 7) (R : Nat) (U V : Int) : Prop extends Ordered c where
  feasibleTotal : R ≤ total c
  low : U < ↑R-1
  lowOther : V < ↑(total c-R)-1
  adaptive : AdaptiveMinimum c R (voteN c 3 3 U V) 4
  batch : TwoBatchMinimum c R (voteN c 3 3 U V) 6

theorem remaining (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D)
    (loss : ¬TwoBatchAtMost c R (voteN c 3 3 U V) (D+1)) :
    D=4 ∧ ∃ s : ColumnIndex 7 7, (∀ j, s.col (s.back j)=j) ∧
      total (s.pull c) = total c ∧ StrictLoss (s.pull c) R U V := by
  have depth : D=4 := Decidable.byContradiction fun h => loss (except_four tree h)
  subst D
  obtain ⟨s,right,order⟩ := ColumnIndex.sorted c
  have keep : s.Keeps c := fun i miss => False.elim (miss (right i))
  have run := s.adaptive keep (by decide) (by decide) tree
  have no : ¬TwoBatchAtMost (s.pull c) R (voteN (s.pull c) 3 3 U V) 5 :=
    fun plan => loss (s.batch keep (by decide) (by decide) plan)
  have pos (i) : 0 < s.pull c i :=
    Nat.pos_of_ne_zero (fun e => no (zero ⟨i,e⟩ run))
  have low : ¬(↑R-1 ≤ U ∨ ↑(total (s.pull c)-R)-1 ≤ V) := fun h => no (tight h run)
  have size : R ≤ total (s.pull c) := Nat.le_of_not_gt (fun h => no (impossible_total h))
  refine ⟨rfl,s,right,s.total_pull keep,⟨⟨pos,order⟩,size,by omega,by omega,
    ⟨run,?_⟩,⟨ExactTotal.ask_all_but_one (by decide) (by decide),?_⟩⟩⟩
  · intro d t
    exact Nat.le_of_not_gt (fun h => no ((except_four t (by omega)).mono (by omega)))
  intro b plan
  exact Nat.le_of_not_gt (fun h => no (plan.mono (by omega)))

theorem of_strict_four (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D)
    (strict : ∀ d : Row 7, total d=total c → Ordered d → R ≤ total d →
      U < ↑R-1 → V < ↑(total d-R)-1 →
      AdaptiveAtMost d R (voteN d 3 3 U V) 4 →
      TwoBatchAtMost d R (voteN d 3 3 U V) 5) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨_,s,_,same,h⟩ := remaining tree loss
  have plan := strict _ same h.toOrdered h.feasibleTotal h.low h.lowOther h.adaptive.1
  exact absurd (h.batch.2 _ plan) (by decide)

#print axioms except_four
#print axioms gap_except_four
#print axioms remaining
#print axioms of_strict_four
end Transfers.Seven
