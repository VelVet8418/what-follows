import CompactFacts

/-!
# Positive support and the first peak

The first-row threshold equals its whole sum. A witness must therefore
contain every occupied column. Every feasible row needs at least a
positive entries because a-1 capacities cannot contain the whole sum.
-/

namespace Transfers.Compact

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

theorem supported (nd : Q.Nodup) (off : ∀ i, i ∉ Q → x i = 0) :
    total x = (Q.map x).sum := by
  rw [total_eq_partial_add nd]
  have empty (i) (hi : i ∈ (List.finRange m).filter (fun i => !decide (i ∈ Q))) :
      x i = 0 := off i (by simpa using hi)
  rw [sum_zero empty, Nat.add_zero]

theorem exhausted (nd : Q.Nodup) (large : total x ≤ (Q.map x).sum)
    (i : Fin m) (hi : i ∉ Q) : x i = 0 := by
  have := list_le_total (List.nodup_cons.mpr ⟨hi,nd⟩) x
  rw [List.map_cons, List.sum_cons] at this
  omega

theorem first_support (hx : Feasible c (totalX a H) x)
    (pass : AboveN x a (capX a H)) :
    ∃ S : List (Fin m), S.Nodup ∧ S.length = a ∧ ∀ i, i ∉ S → x i = 0 := by
  obtain ⟨S,nd,len,big⟩ := pass
  unfold capX at big
  exact ⟨S, nd, len, exhausted nd (by rw [hx.2]; omega)⟩

theorem too_many (hx : Feasible c (totalX a H) x)
    (nd : Q.Nodup) (len : a < Q.length) (pos : ∀ i ∈ Q, 0 < x i) :
    decision c a p H W x ≠ true := by
  intro yes
  unfold decision at yes
  obtain ⟨S,_,size,off⟩ := first_support hx (voteN_true.mp yes).1
  have sub : Q ⊆ S := by
    intro i hi
    apply Decidable.byContradiction
    intro miss
    exact Nat.ne_of_gt (pos i hi) (off i miss)
  have := nd.length_le_of_subset sub
  omega

theorem positive_mem : i ∈ Match.positives x ↔ 0 < x i := by simp [Match.positives]

theorem positive_nd (x : Row m) : (Match.positives x).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange m)

theorem covered (x : Row m) : total x = ((Match.positives x).map x).sum :=
  supported (positive_nd x) (fun _ miss => Nat.eq_zero_of_not_pos fun h => miss (positive_mem.mpr h))

namespace Family

variable (f : Family c a p H A W B L)
include f

theorem sufficient_size (hx : Feasible c (totalX a H) x)
    (off : ∀ i, i ∉ Q → x i = 0) (nd : Q.Nodup) : a ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  have le := Batch.sum_le_const (L := Q) (x := x) (t := N H)
    (fun i _ => Nat.le_trans (hx.1 i) (f.max_cap i))
  have mul := Nat.mul_le_mul_right (N H) (show Q.length ≤ a - 1 by omega)
  rw [← supported nd off, hx.2, totalX] at le
  omega

theorem enough_positives (hx : Feasible c (totalX a H) x) : a ≤ (Match.positives x).length :=
  f.sufficient_size hx (fun _ miss => Nat.eq_zero_of_not_pos fun h =>
    miss (positive_mem.mpr h)) (positive_nd x)

theorem all_positive (hx : Feasible c (totalX a H) x) (nd : Q.Nodup) (len : Q.length = a)
    (off : ∀ i, i ∉ Q → x i = 0) : ∀ i ∈ Q, 0 < x i := by
  intro i hi
  apply Nat.lt_of_not_ge
  intro zero
  have off' (j) (hj : j ∉ Q.erase i) : x j = 0 := by
    by_cases ji : j = i
    · rw [ji]
      omega
    exact off j fun h => hj ((List.mem_erase_of_ne ji).mpr h)
  have := f.sufficient_size hx off' (nd.erase i)
  have := List.length_pos_of_mem hi
  have := List.length_erase_of_mem hi
  omega

end Family

#print axioms too_many
#print axioms Family.enough_positives
#print axioms Family.all_positive

end Transfers.Compact
