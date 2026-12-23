import SevenTiny
import SevenThree
import SevenNearFour
namespace Transfers.SevenTight

variable {R D B : Nat} {c : Row 7} {V : Int}

theorem only_four (o : Ordered c)
    (tree : AdaptiveAtMost c R (label c R V) D)
    (loss : ¬ TwoBatchAtMost c R (label c R V) (D+1)) : D = 4 := by
  by_cases low : D ≤ 2
  · exact False.elim (loss ((depth_two tree low).mono (by omega)))
  by_cases high : 5 ≤ D
  · exact False.elim (loss (ExactTotal.ask_all_but_one (by decide) (by omega)))
  by_cases three : D = 3
  · subst D
    exact False.elim (loss (Six.three_many (by decide) o.pos tree))
  omega

theorem small_bound (o : Ordered c) (small : R ≤ 5)
    (tree : AdaptiveAtMost c R (label c R V) D) : TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  obtain rfl := only_four o tree loss
  by_cases tiny : R ≤ 3
  · exact loss (two_batch_of_sufficient (o.tiny tiny))
  exact loss (SevenSmall.small_four o (by simp; omega) tree)

theorem small_gap (o : Ordered c) (small : R ≤ 5)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (small_bound o small tree.1)

theorem reduction (o : Ordered c)
    (tree : AdaptiveAtMost c R (label c R V) D)
    (loss : ¬ TwoBatchAtMost c R (label c R V) (D+1)) :
    D = 4 ∧ 6 ≤ R ∧ 2 ≤ c 5 ∧ (mass c four : Int) < ↑R+V ∧
    ((mass c core : Int) < ↑R+V ∨
      (Hard c R V 4 ∧ V+2 ≤ (mass c top : Int))) := by
  obtain rfl := only_four o tree loss
  have high : 6 ≤ R := Nat.le_of_not_gt (fun h => loss (small_bound o (by omega) tree))
  have room : 2 ≤ c 5 := by
    apply Nat.le_of_not_gt
    intro small
    apply loss
    apply two_batch_of_sufficient (q := core)
    apply DisjointSupport.hide_units
    intro i hi
    have ge := (by decide : ∀ i : Fin 7, i ∉ core → 5 ≤ i) i hi
    have := o.desc 5 i ge
    have := o.pos i
    omega
  refine ⟨rfl,high,room,?_,?_⟩
  · exact Int.lt_of_not_ge (fun h => loss (four_bound o high h tree))
  by_cases cap : (↑R : Int)+V ≤ mass c core
  · exact Or.inr ⟨⟨o,high,cap,tree,loss⟩,by
      have hn : ¬ (mass c top : Int) ≤ V+1 := fun h => loss (peak_bound o high cap h tree)
      omega⟩
  exact Or.inl (by omega)

#print axioms small_gap
#print axioms reduction
end Transfers.SevenTight
