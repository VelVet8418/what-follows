import RoundCase5
import RoundCase6
import RoundCase7
import RoundCase8
import RoundCase9
import GapSharp

/-!
# Minimum dimension for losing the last round, from depth three to seven

The lower bound is independent of the labels. The attaining examples
have positive capacities, two top-three tests, and achieve all their
costs on the original integer slices. The prefix conclusion holds for
every permutation of the columns.
-/
namespace Transfers.Rounds
variable {m d R : Nat} {c : Row m} {f : Row m → Bool}

theorem Stair.need (st : Stair c R f d) (large : 2 ≤ d) :
    Need (Feasible c R) f d := by
  intro win
  have := (st.2.1 (d-1) (by omega) (by omega)).2 d win
  omega

theorem Stair.columns (st : Stair c R f d) (large : 2 ≤ d) : d+2 ≤ m :=
  dimension large (st.need large)

theorem Stair.exact (st : Stair c R f d) (large : 3 ≤ d) (size : m = d+2)
    {order : List (Fin m)} (perm : order.Perm (List.finRange m)) :
    Gap.Exact c R f order d (d+1) := by
  have b := st.2.1 2 (by decide) (by omega)
  have batch : TwoBatchMinimum c R f (d+1) :=
    ⟨two.mp b.1,fun n h => b.2 n (two.mpr h)⟩
  have low (q) (ok : Sufficient c R f q) : d+1 ≤ q.length :=
    batch.2 _ (two_batch_of_sufficient ok)
  have len := perm.length_eq
  rw [List.length_finRange] at len
  have tail : (order.drop (d+1)).length = 1 := by rw [List.length_drop]; omega
  obtain ⟨j,eq⟩ := List.length_eq_one_iff.mp tail
  have works : Sufficient c R f (order.take (d+1)) := by
    intro x y hx hy same
    apply BatchSharp.fixed_all_except c R f j x y hx hy
    intro i hi
    have ne := ((List.nodup_finRange m).mem_erase_iff.mp hi).1
    have mem := perm.mem_iff.mpr (List.mem_finRange i)
    rw [← List.take_append_drop (d+1) order,eq,List.mem_append,List.mem_singleton] at mem
    exact same i (mem.resolve_right ne)
  refine ⟨st.1,batch,⟨low,_,works,?_⟩,works,?_⟩
  · rw [List.length_take]
    omega
  intro n h
  have := low _ h
  rw [List.length_take] at this
  omega

def Attains (m d : Nat) :=
  ∃ g : Game m, (∀ i, 0 < g.c i) ∧ 0 < g.R ∧ g.R < total g.c ∧
    Stair g.c g.R g.f d ∧ ∀ order : List (Fin m), order.Perm (List.finRange m) →
      Gap.Exact g.c g.R g.f order d (d+1)

private theorem instance_of (large : 3 ≤ d) (size : m = d+2)
    (g : Game m) (pos : ∀ i, 0 < g.c i) (r : 0 < g.R ∧ g.R < total g.c)
    (st : Stair g.c g.R g.f d) : Attains m d :=
  ⟨g,pos,r.1,r.2,st,fun _ perm => st.exact large size perm⟩

theorem minimum_dimension (low : 3 ≤ d) (high : d ≤ 7) :
    Attains (d+2) d ∧ ∀ n, Attains n d → d+2 ≤ n := by
  refine ⟨?_,?_⟩
  · have cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact instance_of low rfl Case5.game (by decide +kernel) (by decide +kernel) Case5.staircase
    · exact instance_of low rfl Case6.game (by decide +kernel) (by decide +kernel) Case6.staircase
    · exact instance_of low rfl Case7.game (by decide +kernel) (by decide +kernel) Case7.staircase
    · exact instance_of low rfl Case8.game (by decide +kernel) (by decide +kernel) Case8.staircase
    exact instance_of low rfl Case9.game (by decide +kernel) (by decide +kernel) Case9.staircase
  rintro n ⟨_,_,_,_,st,_⟩
  exact st.columns (by omega)

#print axioms Stair.exact
#print axioms minimum_dimension
end Transfers.Rounds
