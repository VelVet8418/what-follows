import SevenScreenPlan
import SevenWindowPlan
namespace Transfers.SevenTight
open DisjointSupport
variable {R D B : Nat} {c : Row 7} {V : Int}

theorem separated_bound (o : Ordered c) (sep : (mass c core : Int) < ↑R+V)
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  obtain rfl := only_four o tree loss
  let s : Problem 7 := ⟨c,R,3,V-1,o.pos,of_top (core_leading o) (by unfold mass at sep; omega)⟩
  exact loss (Problem.seven_four (s:=s) tree)

theorem separated_gap (o : Ordered c) (sep : (mass c core : Int) < ↑R+V)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (separated_bound o sep tree.1)

structure Wide (c : Row 7) (R : Nat) (V : Int) : Prop extends Hard c R V 4 where
  low : V+2 ≤ (mass c top : Int)
  lower : (mass c four : Int)+c 5 < ↑R+V
  middle : R ≤ c 0+c 2+c 5

theorem only_wide (o : Ordered c)
    (tree : AdaptiveAtMost c R (label c R V) D)
    (loss : ¬ TwoBatchAtMost c R (label c R V) (D+1)) : D=4 ∧ Wide c R V := by
  obtain ⟨rfl,_,_,_,h⟩ := reduction o tree loss
  obtain ⟨hard,low⟩ := h.resolve_left (fun h => loss (separated_bound o h tree))
  exact ⟨rfl,hard,low,Int.lt_of_not_ge (fun h => loss (window_bound o h tree)),
    Nat.le_of_not_gt (fun h => loss (o.single_plan h tree))⟩

theorem Wide.marked (g : Wide c R V) :
    ∃ i ∈ core, ∃ j ∈ core, i ≠ j ∧
      ((mass c core : Int) = V+c i+c j ∨ (mass c core : Int) = V+c i+c j+1) := by
  obtain ⟨i,hi,j,hj,ne,_,low,high⟩ := g.toOrdered.mark g.lower g.tree g.loss
  have := high g.cap
  exact ⟨i,hi,j,hj,ne,by omega⟩

#print axioms separated_gap
#print axioms only_wide
#print axioms Wide.marked
end Transfers.SevenTight
