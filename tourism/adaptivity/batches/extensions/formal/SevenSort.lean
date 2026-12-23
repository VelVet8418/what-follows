import ColumnSort
import SixGap
import SevenTight
namespace Transfers.Seven
open SevenTight
variable {R D B : Nat} {c : Row 7} {U V : Int}

theorem last_zero (empty : c 6 = 0)
    (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) :=
  (ColumnIndex.shorten 5).reduce (ColumnIndex.shorten_keeps empty) (by decide)
    (by decide) tree (Six.six rfl)

theorem zero (empty : ∃ i, c i = 0)
    (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  obtain ⟨i,hi⟩ := empty
  obtain ⟨s,right,order⟩ := ColumnIndex.sorted c
  have keep : s.Keeps c := fun i miss => False.elim (miss (right i))
  have small := order (s.back i) 6 (by omega)
  have eq : s.pull c (s.back i) = 0 := by unfold ColumnIndex.pull; rw [right,hi]
  exact s.reduce keep (by decide) (by decide) tree (last_zero (by omega))

theorem on_ordered (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D)
    (bound : ∀ d : Row 7, total d=total c → Ordered d →
      AdaptiveAtMost d R (voteN d 3 3 U V) D →
      TwoBatchAtMost d R (voteN d 3 3 U V) (D+1)) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  apply ColumnIndex.reorder tree (by decide) (by decide)
  intro d same desc run
  by_cases empty : ∃ i, d i = 0
  · exact zero empty run
  exact bound d same ⟨fun i => Nat.pos_of_ne_zero (fun h => empty ⟨i,h⟩),desc⟩ run

theorem impossible_total (large : total c < R) :
    TwoBatchAtMost c R (voteN c 3 3 U V) D := by
  apply Six.nothing
  intro x hx _
  have le : total x ≤ total c := Six.sum_mono x c _ (fun i _ => hx.1 i)
  have := hx.2
  omega

theorem impossible_threshold (large : ↑R ≤ U ∨ ↑(total c-R) ≤ V) :
    TwoBatchAtMost c R (voteN c 3 3 U V) D := by
  apply Six.nothing
  intro x hx yes
  obtain ⟨⟨A,na,_,ha⟩,B,nb,_,hb⟩ := voteN_true.mp yes
  have := Batch.subtotal_le na x
  have := Batch.subtotal_le nb (other c x)
  have := hx.2
  have := (other_feasible hx).2
  omega

/-- Arbitrary column order, zeros, empty slices and thresholds outside the feasible range. -/
theorem tight (large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V)
    (tree : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  by_cases bad : ↑R ≤ U ∨ ↑(total c-R) ≤ V
  · exact impossible_threshold bad
  apply on_ordered tree
  intro d same o run
  exact SevenTight.tight_both o (by rw [same]; omega) run

theorem tight_gap (large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V)
    (ha : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 U V) B) : D ≤ B ∧ B ≤ D+1 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (tight large ha.1)⟩

#print axioms zero
#print axioms on_ordered
#print axioms tight
#print axioms tight_gap
end Transfers.Seven
