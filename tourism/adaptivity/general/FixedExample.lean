import Classify
import FixedSupport

/-!
# Exact fixed-list cost in the matching family

Every distinguished or candidate column has a flip edge to every
other column. Each high column has a flip edge to every column outside
the high block. The omitted columns of a sufficient list therefore
fit inside a singleton, the high block, or the unit block. Conversely
the distinguished, high and candidate columns determine the decision.
-/

namespace Transfers.Match

variable {m : Nat} {c x y : Row m} {a p q : Nat} {o i j : Fin m}
  {H B U Q : List (Fin m)}

/-- The donor remains positive and becomes strictly below capacity.
Such a row cannot pass. -/
private theorem drain (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) (yes : decision c a p x = true)
    (big : 2 ≤ c i) (full : x i = c i) (empty : x j = 0) :
    Edge c (totalX a) (decision c a p) i j := by
  have ne : i ≠ j := by
    intro e
    subst j
    omega
  obtain ⟨y, hy, yi, yj, off⟩ := fill_pair (B := [i, j]) (r := x)
    (s := x i - 1) (t := 1) hx (by simp [ne]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) (Nat.le_trans (Nat.sub_le _ _) (hx.1 i))
    (fam.pos j) (by simp [empty]; omega)
  refine ⟨x, y, hx, hy, ⟨ne, by omega, by omega, fun t ti tj => (off t ti tj).symm⟩, ?_⟩
  intro e
  have := passing_full fam hy (e.symm.trans yes) i
  omega

/-- Fill a high block subset containing i. Any column outside the
block can receive one unit from i. -/
theorem Family.high_edge (fam : Family c a p q o H B U) (hi : i ∈ H) (hj : j ∉ H) :
    Edge c (totalX a) (decision c a p) i j := by
  obtain ⟨S, nd, len, sub, mark⟩ := fam.pick_high hi
  have two := fam.two
  have cap : ∀ t ∈ S, c t = a + 1 := fun t ht => fam.ch t (sub ht)
  have sum : (S.map c).sum = totalX a := by
    rw [List.map_congr_left (g := fun _ => a + 1) cap]
    simp [List.map_const', List.sum_replicate_nat, len, totalX]
  obtain ⟨x, hx, full, empty⟩ := fill_support nd sum
  have absent : o ∉ S := by
    intro os
    have := cap o os
    have := fam.co
    omega
  have yes : decision c a p x = true := (classify fam hx).mpr
    (.inl ⟨empty o absent, S, nd, len, sub, fun t ht => (full t ht).trans (cap t ht)⟩)
  exact drain fam hx yes (by rw [fam.ch i hi]; omega) (full i mark)
    (empty j (fun js => hj (sub js)))

private theorem marked_edge (fam : Family c a p q o H B U) (hi : i ∈ o :: B)
    (hj : j ≠ o) (ne : i ≠ j) : Edge c (totalX a) (decision c a p) i j := by
  obtain ⟨S, nd, len, sub, mark, miss⟩ := fam.pick_chosen hi ne
  have two := fam.two
  have cap : ∀ t ∈ S, c t = a := fun t ht => fam.cb t (sub ht)
  have fresh : o ∉ S := by
    intro os
    have := cap o os
    have := fam.co
    omega
  have sum : ((o :: S).map c).sum = totalX a := by
    rw [List.map_cons, List.sum_cons, fam.co, List.map_congr_left (g := fun _ => a) cap]
    simp only [List.map_const', List.sum_replicate_nat]
    exact chosen_total len
  obtain ⟨x, hx, full, empty⟩ := fill_support (List.nodup_cons.mpr ⟨fresh, nd⟩) sum
  have yes : decision c a p x = true := (classify fam hx).mpr
    (.inr ⟨(full o List.mem_cons_self).trans fam.co, S, nd, len, sub,
      fun t ht => (full t (List.mem_cons_of_mem o ht)).trans (cap t ht)⟩)
  have big : 2 ≤ c i := by
    rcases List.mem_cons.mp hi with rfl | ib
    · rw [fam.co]
      omega
    · rw [fam.cb i ib]
      exact two
  exact drain fam hx yes big (full i mark) (empty j (by simp [hj, miss]))

/-- The distinguished column and every candidate have singleton
nonedge classes. If j is distinguished, use the reverse transfer. -/
theorem Family.candidate_edge (fam : Family c a p q o H B U)
    (hi : i ∈ o :: B) (ne : i ≠ j) : Edge c (totalX a) (decision c a p) i j := by
  by_cases root : j = o
  · subst j
    exact (marked_edge fam List.mem_cons_self ne ne.symm).symm
  exact marked_edge fam hi root ne

/-- Every sufficient list omits at most p distinct columns. -/
theorem fixed_lower (fam : Family c a p q o H B U)
    (ok : Sufficient c (totalX a) (decision c a p) Q) : 1 + p + q ≤ Q.length := by
  have cover := sufficient_iff_covers.mp ok
  obtain ⟨T, size, all⟩ : ∃ T : List (Fin m), T.length ≤ p ∧ List.finRange m ⊆ Q ++ T := by
    by_cases skipped : ∃ i ∈ o :: B, i ∉ Q
    · obtain ⟨i, hi, mi⟩ := skipped
      have := fam.two
      have := fam.ap
      refine ⟨[i], by rw [List.length_singleton]; omega, ?_⟩
      intro t _
      apply List.mem_append.mpr
      by_cases it : i = t
      · exact .inr (List.mem_singleton.mpr it.symm)
      exact .inl ((cover i t (fam.candidate_edge hi it)).resolve_left mi)
    by_cases high : ∃ i ∈ H, i ∉ Q
    · obtain ⟨i, hi, mi⟩ := high
      refine ⟨H, Nat.le_of_eq fam.lh, ?_⟩
      intro t _
      apply List.mem_append.mpr
      by_cases th : t ∈ H
      · exact .inr th
      exact .inl ((cover i t (fam.high_edge hi th)).resolve_left mi)
    have seen : o :: B ⊆ Q :=
      fun {t} ht => Decidable.byContradiction fun miss => skipped ⟨t, ht, miss⟩
    refine ⟨U, Nat.le_of_eq fam.lu, ?_⟩
    intro t _
    apply List.mem_append.mpr
    rcases fam.member t with rfl | th | tb | tu
    · exact .inl (seen List.mem_cons_self)
    · exact .inl (Decidable.byContradiction fun miss => high ⟨t, th, miss⟩)
    · exact .inl (seen (List.mem_cons_of_mem o tb))
    · exact .inr tu
  have bound := (List.nodup_finRange m).length_le_of_subset all
  rw [List.length_finRange, List.length_append] at bound
  have := fam.count
  omega

private theorem keep_yes (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) (hy : Feasible c (totalX a) y)
    (same : Agree (o :: (H ++ B)) x y) (yes : decision c a p x = true) :
    decision c a p y = true := by
  have root := same o List.mem_cons_self
  apply (classify fam hy).mpr
  rcases (classify fam hx).mp yes with ⟨zero, S, nd, len, sub, full⟩ |
      ⟨big, S, nd, len, sub, full⟩
  · left
    refine ⟨root.symm.trans zero, S, nd, len, sub, ?_⟩
    intro t ht
    have h : t ∈ H := sub ht
    exact (same t (by simp [h])).symm.trans (full t ht)
  · right
    refine ⟨root.symm.trans big, S, nd, len, sub, ?_⟩
    intro t ht
    have h : t ∈ B := sub ht
    exact (same t (by simp [h])).symm.trans (full t ht)

/-- The fixed optimum is attained by omitting exactly the unit block.
The lower bound allows arbitrary lists, including repeated questions. -/
theorem fixed_example (fam : Family c a p q o H B U) :
    Minimum c (totalX a) (decision c a p) (1 + p + q) := by
  refine ⟨fun _ ok => fixed_lower fam ok, o :: (H ++ B), ?_, ?_⟩
  · intro x y hx hy same
    rw [Bool.eq_iff_iff]
    exact ⟨keep_yes fam hx hy same, keep_yes fam hy hx (fun t ht => (same t ht).symm)⟩
  · rw [List.length_cons, List.length_append, fam.lh, fam.lb]
    omega

#print axioms Family.high_edge
#print axioms Family.candidate_edge
#print axioms fixed_lower
#print axioms fixed_example

end Transfers.Match
