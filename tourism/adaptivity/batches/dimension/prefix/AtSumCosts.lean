import AtSumDecision

/-!
# Exact costs at the sum of the ranks

Place the residual unit at j to bound certificates from below.
Place it in Y instead to force a query at the last member of O
in every nonincreasing capacity order.
-/

namespace Transfers.AtSum.Family

variable {m a p : Nat} {c x : Row m} {O Y order : List (Fin m)} {j i w : Fin m}
  (f : Family c a p Y O j)
include f

theorem fixed_list : Sufficient c (amount a) (decision c a p) O := by
  intro x y hx hy same
  rw [Bool.eq_iff_iff, f.classify hx, f.classify hy]
  exact ⟨fun full i hi => (same i hi).symm.trans (full i hi),
    fun full i hi => (same i hi).trans (full i hi)⟩

/-- Every choice of location for the extra unit outside O is feasible. -/
private theorem place (miss : w ∉ O) :
    ∃ x, Feasible c (amount a) x ∧ decision c a p x = true ∧
      ∀ t, t ∉ O → t ≠ w → x t = 0 := by
  let x : Row m := fun t => if t ∈ O then 2 else if t = w then 1 else 0
  have full (t) (ht : t ∈ O) : x t = 2 := by simp [x, ht]
  have off (t) (ht : t ∉ O) (ne : t ≠ w) : x t = 0 := by simp [x, ht, ne]
  have hx : Feasible c (amount a) x := by
    constructor
    · intro t
      by_cases ht : t ∈ O
      · rw [full t ht, f.co t ht]
        exact Nat.le_refl _
      have := f.pos t
      simp only [x, ite_eq_right ht]
      split <;> omega
    · have empty (t) (ht : t ∉ w :: O) : x t = 0 := by
        rw [List.mem_cons, not_or] at ht
        exact off t ht.2 ht.1
      rw [Compact.supported (List.nodup_cons.mpr ⟨miss, f.ond⟩) empty,
        List.map_cons, List.sum_cons, Compact.sum_const full, f.os, amount]
      have : x w = 1 := by simp [x, miss]
      omega
  exact ⟨x, hx, (f.classify hx).mpr full, off⟩

private theorem spill (hx : Feasible c (amount a) x) (yes : decision c a p x = true)
    (hi : i ∈ O) (out : w ∉ O) (empty : x w = 0) :
    ∃ y, Feasible c (amount a) y ∧ Transfer i w x y ∧ decision c a p x ≠ decision c a p y := by
  have full := (f.classify hx).mp yes i hi
  have ne : i ≠ w := fun e => out (e ▸ hi)
  obtain ⟨y, hy, tr⟩ := Batch.move_unit hx ne (by omega) (by rw [empty]; exact f.pos w)
  refine ⟨y, hy, tr, ?_⟩
  intro eq
  have := (f.classify hy).mp (eq.symm.trans yes) i hi
  have := tr.loss
  omega

theorem certificate_max (n : Nat) :
    CertificatesAtMost c (amount a) (decision c a p) n ↔ a - 1 ≤ n := by
  constructor
  · intro ok
    obtain ⟨x, hx, yes, empty⟩ := f.place f.jo
    obtain ⟨Q, len, cert⟩ := ok x hx
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨i, hi, mi⟩ := untouched (Q := Q) f.ond (by rw [f.os]; omega)
    obtain ⟨w, hw, mw⟩ := untouched (Q := Q) f.ynd (by rw [f.ys]; have := f.ap; omega)
    have wj : w ≠ j := by
      have := f.cy w hw
      have := f.cj
      intro eq
      subst w
      omega
    obtain ⟨y, hy, tr, diff⟩ := f.spill hx yes hi (f.yo hw) (empty w (f.yo hw) wj)
    exact diff (cert y hy (Batch.transfer_agree tr mi mw))
  intro bound x hx
  exact ⟨O, by rw [f.os]; exact bound, fun y hy => f.fixed_list x y hx hy⟩

theorem adaptive : AdaptiveMinimum c (amount a) (decision c a p) (a - 1) :=
  ⟨f.os ▸ adaptive_of_sufficient f.fixed_list,
    fun n ok => (f.certificate_max n).mp (certificates_of_adaptive ok)⟩

theorem fixed : Minimum c (amount a) (decision c a p) (a - 1) :=
  ⟨fun _ works => f.adaptive.2 _ (adaptive_of_sufficient works), O, f.fixed_list, f.os⟩

theorem two_batch : TwoBatchMinimum c (amount a) (decision c a p) (a - 1) :=
  ⟨f.os ▸ two_batch_of_sufficient f.fixed_list,
    fun n ok => f.adaptive.2 n (adaptive_of_two_batch ok)⟩

theorem prefix_minimum (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i)) :
    PrefixMinimum c (amount a) (decision c a p) order (a + p - 1) := by
  have two := f.two
  have ap := f.ap
  have len : (Y ++ O).length = a + p - 1 := by
    rw [List.length_append, f.ys, f.os]
    omega
  constructor
  · have ok := prefix_sufficient_of_order f.pos two (Nat.le_trans two ap) perm sorted
      (u := capX a) (v := capY p) f.adaptive.1
    rw [show a - 1 + max a p = a + p - 1 by omega] at ok
    exact ok
  intro k works
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨t, ht, miss⟩ := untouched (Q := order.take k) f.both
    (by rw [List.length_take, len]; omega)
  have later (w) (mw : w ∉ order.take k) : w ∈ order.drop k := by
    have hw := perm.mem_iff.mpr (List.mem_finRange w)
    rw [← List.take_append_drop k order] at hw
    exact (List.mem_append.mp hw).resolve_left mw
  obtain ⟨i, hi, mi⟩ : ∃ i ∈ O, i ∉ order.take k := by
    rcases List.mem_append.mp ht with ty | to'
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil O (List.length_pos_iff.mp (by rw [f.os]; omega))
      refine ⟨i, hi, fun seen => ?_⟩
      have := sorted.rel_of_mem_take_of_mem_drop seen (later t miss)
      rw [f.cy t ty, f.co i hi] at this
      omega
    exact ⟨t, to', miss⟩
  have mj : j ∉ order.take k := by
    intro seen
    have := sorted.rel_of_mem_take_of_mem_drop seen (later i mi)
    rw [f.co i hi, f.cj] at this
    omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil Y (List.length_pos_iff.mp (by rw [f.ys]; omega))
  obtain ⟨x, hx, yes, empty⟩ := f.place (f.yo hw)
  have jw : j ≠ w := by
    have := f.cy w hw
    have := f.cj
    intro eq
    subst w
    omega
  obtain ⟨y, hy, tr, diff⟩ := f.spill hx yes hi f.jo (empty j f.jo jw)
  exact diff (works x y hx hy (Batch.transfer_agree tr mi mj))

end Transfers.AtSum.Family
