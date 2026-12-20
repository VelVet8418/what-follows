import AtSumBase

/-!
# Characterizing the decision

The second test forces the mass on Y to be at most one. If O is
below capacity, that test leaves a unit both in Y and at j, so the
positive support is too large for the first test.
-/

namespace Transfers.AtSum.Family

variable {m a p : Nat} {c x : Row m} {O Y : List (Fin m)} {j : Fin m}
  (f : Family c a p Y O j)
include f

theorem second (hx : Feasible c (amount a) x) :
    AboveN (other c x) p (capY p) ↔ (Y.map x).sum ≤ 1 := by
  have bal := mass_other_sum (U := Y) (fun i _ => hx.1 i)
  rw [Compact.sum_const f.cy, f.ys] at bal
  unfold capY
  constructor
  · rintro ⟨Q, nd, len, high⟩
    have sub : Q ⊆ Y := by
      intro i hi
      apply Decidable.byContradiction
      intro miss
      have small : c i ≤ 2 := by
        rcases (f.members i).resolve_left miss with ho | eq
        · rw [f.co i ho]
          decide
        rw [eq, f.cj]
        decide
      have bound (t) (_ : t ∈ Q.erase i) : other c x t ≤ 5 := by
        unfold other
        rcases f.members t with h | h | eq
        · rw [f.cy t h]
          omega
        · rw [f.co t h]
          omega
        rw [eq, f.cj]
        omega
      have le := Batch.sum_le_const bound
      rw [List.length_erase_of_mem hi, len] at le
      rw [Batch.list_mass _ hi] at high
      have : other c x i ≤ 2 := Nat.le_trans (Nat.sub_le _ _) small
      have := List.length_pos_of_mem hi
      omega
    have perm : Q.Perm Y := by
      apply (List.perm_ext_iff_of_nodup nd f.ynd).mpr
      intro i
      refine ⟨fun hi => sub hi, fun hi => ?_⟩
      apply Decidable.byContradiction
      intro miss
      have inc : i :: Q ⊆ Y := List.cons_subset.mpr ⟨hi, sub⟩
      have := (List.nodup_cons.mpr ⟨miss, nd⟩).length_le_of_subset inc
      rw [List.length_cons, len, f.ys] at this
      omega
    rw [(perm.map _).sum_nat] at high
    omega
  intro low
  exact ⟨Y, f.ynd, f.ys, by omega⟩

theorem classify (hx : Feasible c (amount a) x) :
    decision c a p x = true ↔ ∀ i ∈ O, x i = 2 := by
  have bal := hx.2
  rw [f.mass, amount] at bal
  have out : ∃ w, w ∉ O ∧ 0 < x w := by
    apply Classical.byContradiction
    intro none
    have off (w) (miss : w ∉ O) : x w = 0 :=
      Nat.eq_zero_of_not_pos fun h => none ⟨w, miss, h⟩
    have le := mass_sum_le (U := O) (fun i _ => hx.1 i)
    rw [← Compact.supported f.ond off, hx.2, amount, Compact.sum_const f.co, f.os] at le
    omega
  rw [decision, voteN_true, PassN, f.second hx]
  constructor
  · rintro ⟨⟨Q, nd, len, high⟩, low⟩ i hi
    have ci := f.co i hi
    have xi := hx.1 i
    apply Decidable.byContradiction
    intro short
    have lt := Batch.sum_lt_of_cell (fun k _ => hx.1 k) hi (by omega)
    rw [Compact.sum_const f.co, f.os] at lt
    have := hx.1 j
    have := f.cj
    have pos (t) (ht : t ∈ O) : 0 < x t := by
      have le := Batch.sum_le_const (L := O.erase t) (x := x) (t := 2)
        (fun k hk => Nat.le_trans (hx.1 k) (Nat.le_of_eq (f.co k (List.mem_of_mem_erase hk))))
      rw [List.length_erase_of_mem ht, f.os] at le
      rw [Batch.list_mass _ ht] at bal
      have := f.two
      omega
    obtain ⟨w, wy, xw⟩ : ∃ w ∈ Y, 0 < x w := by
      apply Classical.byContradiction
      intro none
      have := Compact.sum_zero (Q := Y) (x := x)
        (fun t ht => Nat.eq_zero_of_not_pos fun h => none ⟨t, ht, h⟩)
      omega
    have mem (t) (ht : 0 < x t) : t ∈ Q := by
      apply Decidable.byContradiction
      intro miss
      unfold capX at high
      exact Nat.ne_of_gt ht (Compact.exhausted nd (by rw [hx.2]; omega) t miss)
    have wj : w ≠ j := by have := f.cy w wy; intro e; subst w; omega
    have clean := List.nodup_cons.mpr ⟨f.jo, f.ond⟩
    have clean' : (w :: j :: O).Nodup := List.nodup_cons.mpr ⟨by simp [wj, f.yo wy], clean⟩
    have sub : w :: j :: O ⊆ Q := List.cons_subset.mpr ⟨mem w xw,
      List.cons_subset.mpr ⟨mem j (by omega), fun {_} ht => mem _ (pos _ ht)⟩⟩
    have := clean'.length_le_of_subset sub
    rw [List.length_cons, List.length_cons, f.os, len] at this
    omega
  intro full
  obtain ⟨w, miss, pos⟩ := out
  have sum := Compact.sum_const full
  rw [f.os] at sum
  refine ⟨⟨w :: O, List.nodup_cons.mpr ⟨miss, f.ond⟩, ?_, ?_⟩, by omega⟩
  · rw [List.length_cons, f.os]
    have := f.two
    omega
  rw [List.map_cons, List.sum_cons, sum, capX, amount]
  omega

end Transfers.AtSum.Family
