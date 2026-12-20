import CompactSupport

/-!
# A single occupant outside A

Two distinct columns outside A have capacity sum at most 2H-1.
Hence an a-element witness missing any large column cannot contain
the whole first-row mass.
-/

namespace Transfers.Compact.Family

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

variable (f : Family c a p H A W B L)
include f

private theorem on_middle (hi : i ∉ A) (eq : c i = H) : i ∈ W := by
  have := f.high
  rcases (f.member i).resolve_left hi with hw | rfl | hl
  · exact hw
  · have := f.cb
    omega
  · have := f.cl i hl
    omega

theorem outside_pair (hi : i ∉ A) (hj : j ∉ A) (ij : i ≠ j) : c i + c j ≤ N H := by
  have := f.outside hi
  have := f.outside hj
  unfold N
  apply Nat.le_of_not_gt
  intro larger
  exact ij (f.inj i (f.on_middle hi (by omega)) j (f.on_middle hj (by omega)) (by omega))

private theorem no_two_outside (hx : Feasible c (totalX a H) x)
    (nd : Q.Nodup) (len : Q.length = a) (off : ∀ k, k ∉ Q → x k = 0)
    (hi : i ∈ Q) (mi : i ∉ A) (hj : j ∈ Q) (mj : j ∉ A) (ij : i ≠ j) : False := by
  have hj' := nd.mem_erase_iff.mpr ⟨ij.symm, hj⟩
  let U := (Q.erase i).erase j
  have size : U.length + 1 = a - 1 := by
    unfold U
    rw [List.length_erase_of_mem hj', List.length_erase_of_mem hi, len]
    have := f.two
    omega
  have mul := congrArg (· * N H) size
  rw [Nat.succ_mul] at mul
  have sum := supported nd off
  rw [hx.2, Batch.list_mass x hi, Batch.list_mass x hj', totalX] at sum
  have upper := Batch.sum_le_const (L := U) (x := x) (t := N H)
    (fun k _ => Nat.le_trans (hx.1 k) (f.max_cap k))
  have := f.outside_pair mi mj ij
  have := hx.1 i
  have := hx.1 j
  unfold U at mul upper
  omega

theorem sole (hx : Feasible c (totalX a H) x) (pass : AboveN x a (capX a H)) :
    ∃ i, i ∉ A ∧ x i = residual c x A := by
  obtain ⟨S,nd,len,off⟩ := first_support hx pass
  obtain ⟨i,hi,mi⟩ := untouched (Q := A) nd (by have := f.la; omega)
  have blank (j) (hj : j ∉ i :: A) : x j = 0 := by
    rw [List.mem_cons, not_or] at hj
    apply off
    exact fun inS => f.no_two_outside hx nd len off hi mi inS hj.2 (Ne.symm hj.1)
  have sum := supported (List.nodup_cons.mpr ⟨mi,f.ad⟩) blank
  rw [hx.2, List.map_cons, List.sum_cons] at sum
  have := f.residual_eq hx
  exact ⟨i, mi, by omega⟩

theorem occupies (hx : Feasible c (totalX a H) x) (mi : i ∉ A)
    (full : x i = residual c x A) :
    AboveN x a (capX a H) ∧ ∀ k, k ∉ A → k ≠ i → x k = 0 := by
  have nd := List.nodup_cons.mpr ⟨mi, f.ad⟩
  have sum : ((i :: A).map x).sum = totalX a H := by
    rw [List.map_cons, List.sum_cons, full, Nat.add_comm, f.residual_eq hx]
  refine ⟨⟨i :: A, nd, f.la, by rw [sum]; unfold capX; omega⟩, ?_⟩
  intro k mk ki
  exact exhausted nd (by rw [hx.2, sum]; exact Nat.le_refl _) k (by simp [mk,ki])

theorem first_iff (hx : Feasible c (totalX a H) x) :
    AboveN x a (capX a H) ↔ ∃ i, i ∉ A ∧ x i = residual c x A :=
  ⟨f.sole hx, fun ⟨_,mi,full⟩ => (f.occupies hx mi full).1⟩

theorem residual_one (hx : Feasible c (totalX a H) x) (eq : residual c x A = 1) :
    AboveN x a (capX a H) := by
  have some : ∃ i, i ∉ A ∧ 0 < x i := by
    apply Classical.byContradiction
    intro none
    have off (i) (hi : i ∉ A) : x i = 0 :=
      Nat.eq_zero_of_not_pos fun gt => none ⟨i,hi,gt⟩
    have := supported f.ad off
    have := hx.2
    have := f.residual_eq hx
    omega
  obtain ⟨i,mi,pos⟩ := some
  have := f.residual_bound hx mi
  exact (f.occupies hx mi (by omega)).1

end Transfers.Compact.Family

#print axioms Transfers.Compact.Family.outside_pair
#print axioms Transfers.Compact.Family.first_iff
