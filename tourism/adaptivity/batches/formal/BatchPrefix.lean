import BatchChoice

/-!
# Cutting an ordered prefix at depth d+1

The previous bound for arbitrary peak lengths specializes to any
nonincreasing capacity order, with no restriction on how ties are broken.
-/

namespace Transfers

variable {m : Nat}

/-- The prefix before p has length d+1. Two distinct members can each
    be omitted, leaving a choice of only two possible second queries. -/
def BoundaryPlan (c : Row m) (R : Nat) (f : Row m → Bool)
    (order : List (Fin m)) (d : Nat) : Prop :=
  ∃ E p L b h, order = E ++ p :: L ∧ E.length = d + 1 ∧ L ≠ [] ∧
    b ∈ E ∧ h ∈ E ∧ b ≠ h ∧ BatchChoice c R f E p b ∧ BatchChoice c R f E p h

namespace Batch

variable {c : Row m} {R d P : Nat} {u v : Int} {order : List (Fin m)}

def Derivation (c : Row m) (d : Nat) : Prop :=
  ∀ {R u v E p L}, Setup c R d u v E p L → Laws c R u v E p L

theorem sorted_exists (c : Row m) :
    ∃ order : List (Fin m), order.Perm (List.finRange m) ∧
      order.Pairwise (fun a b => c b ≤ c a) := by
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
  exact ⟨l, perm, ordered⟩

theorem fixed_prefix (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (vote c u v) d) :
    Sufficient c R (vote c u v) (order.take (d + 2)) := by
  rw [← voteN_two c u v] at ok ⊢
  exact prefix_sufficient_of_order pos (Nat.le_refl 2) (Nat.le_refl 2) perm sorted ok

private theorem cut (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (vote c u v) d) (three : 3 ≤ d)
    (miss : ¬ Sufficient c R (vote c u v) (order.take (d + 1))) :
    ∃ p L, order = order.take (d + 1) ++ p :: L ∧
      Setup c R d u v (order.take (d + 1)) p L ∧
      Sufficient c R (vote c u v) (order.take (d + 1) ++ [p]) := by
  have split := List.take_append_drop (d + 1) order
  have nonempty : order.drop (d + 1) ≠ [] := by
    intro nil
    rw [nil, List.append_nil] at split
    apply miss
    rw [split]
    intro x y _ _ eq
    exact congrArg _ (funext fun k => eq k (perm.mem_iff.mpr (List.mem_finRange k)))
  obtain ⟨p, L, suffix⟩ := List.exists_cons_of_ne_nil nonempty
  rw [suffix] at split
  have enough : d + 1 ≤ order.length :=
    Nat.le_of_not_gt (fun lt => nonempty (List.drop_eq_nil_of_le (Nat.le_of_lt lt)))
  have tail : L ≠ [] := by
    intro nil
    rw [nil] at split
    have all (k) : k ∈ order.take (d + 1) ++ [p] :=
      split.symm ▸ perm.mem_iff.mpr (List.mem_finRange k)
    apply miss
    apply sufficient_iff_covers.mpr
    rintro i j ⟨_, _, _, _, tr, _⟩
    by_cases hi : i ∈ order.take (d + 1)
    · exact .inl hi
    by_cases hj : j ∈ order.take (d + 1)
    · exact .inr hj
    have ip : i = p := by simpa [hi] using all i
    have jp : j = p := by simpa [hj] using all j
    exact False.elim (tr.distinct (ip.trans jp.symm))
  have full : (order.take (d + 1) ++ p :: L).Perm (List.finRange m) := by
    rw [split]
    exact perm
  have arranged : (order.take (d + 1) ++ p :: L).Pairwise (fun a b => c b ≤ c a) := by
    rw [split]
    exact sorted
  obtain ⟨_, rest, before⟩ := List.pairwise_append.mp arranged
  have good := fixed_prefix pos perm sorted ok
  rw [show d + 2 = (d + 1) + 1 from rfl, List.take_add, suffix] at good
  exact ⟨p, L, split.symm,
    ⟨ok, pos, List.length_take_of_le enough, three, full, tail,
      fun i hi => before i hi p List.mem_cons_self, (List.pairwise_cons.mp rest).1⟩, good⟩

theorem plan_of_missing (derive : Derivation c d) (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (vote c u v) d) (three : 3 ≤ d)
    (miss : ¬ Sufficient c R (vote c u v) (order.take (d + 1))) :
    BoundaryPlan c R (vote c u v) order d := by
  obtain ⟨p, L, split, s, good⟩ := cut pos perm sorted ok three miss
  have hasInput : ∃ z, Feasible c R z := by
    apply Classical.byContradiction
    intro none
    exact miss (fun x _ hx => False.elim (none ⟨x, hx⟩))
  obtain ⟨z, hz⟩ := hasInput
  obtain ⟨b, h, hb, hh, bh, cb, ch⟩ :=
    two_choices s (derive s) (derive (s.reverse hz)) good miss
  exact ⟨_, p, L, b, h, split, s.len, s.tail, hb, hh, bh, cb, ch⟩

theorem tight_case (derive : Derivation c d) (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (vote c u v) d)
    (prefixMin : PrefixMinimum c R (vote c u v) order P)
    (long : 5 ≤ P) (short : d + 2 ≤ P) :
    P = d + 2 ∧ AdaptiveMinimum c R (vote c u v) d ∧
      BoundaryPlan c R (vote c u v) order d := by
  have le := prefixMin.2 _ (fixed_prefix pos perm sorted ok)
  refine ⟨by omega, ⟨ok, ?_⟩, plan_of_missing derive pos perm sorted ok (by omega) ?_⟩
  · intro n hn
    have := prefixMin.2 _ (fixed_prefix pos perm sorted hn)
    omega
  · intro works
    have := prefixMin.2 _ works
    omega

theorem upper (derive : Derivation c d) (pos : ∀ t, 0 < c t)
    (ok : AdaptiveAtMost c R (vote c u v) d) :
    TwoBatchAtMost c R (vote c u v) (d + 1) := by
  by_cases small : d ≤ 2
  · exact (depth_two ok small).mono (by omega)
  obtain ⟨order, perm, sorted⟩ := sorted_exists c
  by_cases works : Sufficient c R (vote c u v) (order.take (d + 1))
  · exact (two_batch_of_sufficient works).mono (by rw [List.length_take]; omega)
  obtain ⟨E, p, L, b, h, _, len, _, hb, _, _, cb, _⟩ :=
    plan_of_missing derive pos perm sorted ok (by omega) works
  exact (cb.cost hb).mono (Nat.le_of_eq len)

#print axioms plan_of_missing
#print axioms tight_case
#print axioms upper

end Batch
end Transfers
