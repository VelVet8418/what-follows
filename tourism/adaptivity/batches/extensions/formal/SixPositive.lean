import SixZeroImpossible
namespace Transfers.Six
open Batch

variable {m R v : Nat} {c : Row m} {r j : Fin m} {V : Int}
variable {p : Nat → Fin m} {next : Nat → Tree m}

theorem Lift.zero_fails (d : Lift c R V r v j p)
    (bad : ¬GoodBranch c R (test c R V) r v)
    (unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l) :
    NoZero c R V r v j := by
  intro x hx xr xj yes
  have n := room_three d.run bad
  have amt := d.amount hx xr xj yes
  have := hx.1 (p 0)
  obtain ⟨a,top⟩ := get_top c d.size r j
  have z : Zero c R V r v j p a (R-v-1) :=
    ⟨d,top,by omega,by omega,by omega,by rw [← xr]; exact hx.1 _⟩
  exact z.impossible bad unique

/-- Exact positive-root dichotomy, using the project's decision-tree and peak semantics.
    A branch requiring more than three simultaneous follow-up queries yields a
    two-batch strategy of total cost at most four on the whole slice. -/
theorem positive_root (size : m = 6) (pos : ∀ i, 0 < c i)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3)
    (pv : 0 < v) (bad : ¬GoodBranch c R (voteN c 3 3 (↑R-1) V) r v) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  by_cases tie : ∃ i l, i ≠ r ∧ l ≠ r ∧ i ≠ l ∧ c i = c l
  · obtain ⟨i,l,ir,lr,il,eq⟩ := tie
    exact TwoRoots.six_columns size pos ir lr il eq sol depth
  have unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l :=
    fun i l ir lr il eq => tie ⟨i,l,ir,lr,il,eq⟩
  obtain ⟨j,p,run⟩ := get_run (by omega) sol depth v
  have d : Lift c R V r v j p := ⟨run,by omega,pos,pv⟩
  exact d.no_zero_batch bad (d.zero_fails bad unique) sol depth

theorem positive_or_zero (size : m = 6) (pos : ∀ i, 0 < c i)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3)
    (zero : GoodBranch c R (voteN c 3 3 (↑R-1) V) r 0) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  apply Classical.byContradiction
  intro no
  apply no
  apply branches_batch (r := r)
  intro x _
  by_cases z : x r = 0
  · rw [z]; exact zero
  exact Classical.byContradiction
    (fun bad => no (positive_root size pos sol depth (Nat.pos_of_ne_zero z) bad))

#print axioms positive_root
#print axioms positive_or_zero
