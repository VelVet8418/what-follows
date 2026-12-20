import Top
import Selection

/-!
# Finding a transfer at the end of a prefix

Order columns by nonincreasing capacity, with ties allowed. If a prefix
is insufficient but the next two indices have no edge, the first of those
two can be appended and the prefix is still insufficient. Hence some
adjacent pair in the suffix must have an edge.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {h k d R : Nat} {f : Row m → Bool}
variable {E : List (Fin m)} {i j : Fin m}

theorem length_largestColumns (c : Row m) (n : Nat) : (largestColumns c n).length ≤ n := by
  rw [largestColumns, List.length_take]
  omega

/-- Omitting j means a sufficient list must contain all its neighbors.
If i is a non-neighbor, it can be removed as well. -/
private theorem extend_prefix (pos : 0 < c j) (mj : j ∉ E) (ij : i ≠ j)
    (no : ¬ Edge c R f i j) (miss : ¬ Sufficient c R f E) :
    ¬ Sufficient c R f (E ++ [i]) := by
  intro works
  have absent (a : Fin m) (ma : a ∉ E) : ¬ Edge c R f j a := by
    intro edge
    have hit := sufficient_iff_covers.mp works _ _ edge
    have eq : a = i := by simpa [mj, ij.symm, ma] using hit
    subst a
    exact no edge.symm
  apply miss
  apply sufficient_iff_covers.mpr
  intro a b ab
  by_cases ha : a ∈ E
  · exact .inl ha
  by_cases hb : b ∈ E
  · exact .inr hb
  exact False.elim (nonedge_trans pos (fun e => absent a ha e.symm) (absent b hb) ab)

/-- Move the cut through a sorted full permutation. -/
private theorem suffix_edge (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (E L : List (Fin m)) (nd : (E ++ L).Nodup)
    (ordered : (E ++ L).Pairwise (fun a b => c b ≤ c a))
    (full : ∀ t, t ∈ E ++ L) (target : d + max h k ≤ E.length)
    (miss : ¬ Sufficient c R f E) :
    ∃ P i j, Frame c h k d P i j ∧ Edge c R f i j := by
  induction L generalizing E with
  | nil =>
    apply False.elim
    apply miss
    intro x y _ _ same
    exact congrArg f (funext fun t => same t (by simpa using full t))
  | cons i L ih =>
    cases L with
    | nil =>
      apply False.elim
      apply miss
      apply sufficient_iff_covers.mpr
      rintro a b ⟨_, _, _, _, tr, _⟩
      by_cases ha : a ∈ E
      · exact .inl ha
      by_cases hb : b ∈ E
      · exact .inr hb
      have ai : a = i := by simpa [ha] using full a
      have bi : b = i := by simpa [hb] using full b
      exact False.elim (tr.distinct (ai.trans bi.symm))
    | cons j L =>
      obtain ⟨ed, ld, disjoint⟩ := List.nodup_append.mp nd
      have mi : i ∉ E := fun hi => disjoint i hi i List.mem_cons_self rfl
      have mj : j ∉ E := fun hj =>
        disjoint j hj j (List.mem_cons_of_mem i List.mem_cons_self) rfl
      have ij : i ≠ j := fun e => (List.nodup_cons.mp ld).1 (by simp [e])
      by_cases edge : Edge c R f i j
      · obtain ⟨_, rest, before⟩ := List.pairwise_append.mp ordered
        refine ⟨E, i, j, ⟨hx, hy, ed, target, mi, mj, ij, ?_, ?_⟩, edge⟩
        · intro t ht
          exact ⟨before t ht i List.mem_cons_self,
            before t ht j (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · intro t ht ti tj
          have mem := (List.mem_append.mp (full t)).resolve_left ht
          have after := (List.mem_cons.mp mem).resolve_left ti
          obtain ⟨fromI, tail⟩ := List.pairwise_cons.mp rest
          exact ⟨fromI t after,
            (List.pairwise_cons.mp tail).1 t ((List.mem_cons.mp after).resolve_left tj)⟩
      · have more := extend_prefix (pos j) mj ij edge miss
        apply ih (E ++ [i]) _ _ _ _ more
        · simpa using nd
        · simpa using ordered
        · simpa using full
        · rw [List.length_append]
          omega

/-- The prefix argument works for every nonincreasing permutation,
with no prescribed order among columns of equal capacity. -/
theorem prefix_edge_of_order {l : List (Fin m)}
    (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : l.Perm (List.finRange m))
    (ordered : l.Pairwise (fun a b => c b ≤ c a))
    (miss : ¬ Sufficient c R f (l.take (d + max h k))) :
    ∃ E i j, Frame c h k d E i j ∧ Edge c R f i j := by
  let n := d + max h k
  have nd := perm.symm.nodup (List.nodup_finRange m)
  have full (t) : t ∈ l := perm.mem_iff.mpr (List.mem_finRange t)
  change ¬ Sufficient c R f (l.take n) at miss
  have enough : n ≤ l.length := by
    apply Nat.le_of_not_gt
    intro short
    apply miss
    have empty : l.drop n = [] := List.length_eq_zero_iff.mp (by rw [List.length_drop]; omega)
    have eq := List.take_append_drop n l
    rw [empty, List.append_nil] at eq
    rw [eq]
    intro x y _ _ same
    exact congrArg f (funext fun t => same t (full t))
  apply suffix_edge pos hx hy (l.take n) (l.drop n) _ _ _ _ miss
  · rw [List.take_append_drop]
    exact nd
  · rw [List.take_append_drop]
    exact ordered
  · rw [List.take_append_drop]
    exact full
  · exact Nat.le_of_eq (List.length_take_of_le enough).symm

/-- If the prescribed prefix fails, two consecutive later columns support
a transfer that changes the decision. E contains all earlier columns. -/
theorem prefix_edge (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (miss : ¬ Sufficient c R f (largestColumns c (d + max h k))) :
    ∃ E i j, Frame c h k d E i j ∧ Edge c R f i j := by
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
  exact prefix_edge_of_order pos hx hy perm ordered miss

#print axioms length_largestColumns
#print axioms prefix_edge_of_order
#print axioms prefix_edge

end Transfers
