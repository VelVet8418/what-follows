import Peaks

/-!
# Choosing the largest columns

The fixed list is a prefix in order of decreasing capacity. Tied columns
may occur on either side of the cut.
-/

namespace Transfers

/-- Sort all indices by nonincreasing capacity and return the first n. -/
def largestColumns {m : Nat} (c : Row m) (n : Nat) : List (Fin m) :=
  ((List.finRange m).mergeSort (fun i j => decide (c j ≤ c i))).take n

theorem largestColumns_large {m d : Nat} (c : Row m) (two : 2 ≤ d) (size : d + 2 ≤ m) :
    Large c (largestColumns c (d + 2)) d := by
  let before := fun i j : Fin m => decide (c j ≤ c i)
  let l := (List.finRange m).mergeSort before
  have trans (i j k : Fin m) : before i j = true → before j k = true →
      before i k = true := by
    simp only [before, decide_eq_true_iff]
    exact fun h₁ h₂ => Nat.le_trans h₂ h₁
  have compare (i j : Fin m) : (before i j || before j i) = true := by
    simp only [before, Bool.or_eq_true, decide_eq_true_iff]
    exact Nat.le_total _ _
  have ordered : l.Pairwise (fun i j => c j ≤ c i) := by
    simpa only [before, decide_eq_true_iff] using
      (List.pairwise_mergeSort (le := before) trans compare (List.finRange m))
  have perm : l.Perm (List.finRange m) := List.mergeSort_perm _ _
  have nd := perm.symm.nodup (List.nodup_finRange m)
  have count : l.length = m := by rw [perm.length_eq, List.length_finRange]
  change Large c (l.take (d + 2)) d
  refine ⟨(List.take_sublist _ _).nodup nd, List.length_take_of_le (by omega), two, ?_⟩
  intro k hk t ht
  have mem : t ∈ l := perm.mem_iff.mpr (List.mem_finRange t)
  rw [← List.take_append_drop (d + 2) l] at mem
  exact ordered.rel_of_mem_take_of_mem_drop hk ((List.mem_append.mp mem).resolve_left ht)

theorem large_exists {m d : Nat} (c : Row m) (two : 2 ≤ d) (size : d + 2 ≤ m) :
    ∃ E, Large c E d :=
  ⟨_, largestColumns_large c two size⟩

#print axioms large_exists

end Transfers
