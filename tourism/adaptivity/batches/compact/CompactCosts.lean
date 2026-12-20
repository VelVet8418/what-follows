import CompactClassify
import CompactLower

/-!
# The minimum fixed, adaptive, two-batch and certificate costs

A tree path certifies its input. Conversely, any a positive answers
in this family are a certificate. A passing completion exhausts the
entire row total at precisely these positions.
-/

namespace Transfers

variable {m : Nat} {c x y : Row m} {f : Row m → Bool} {R n : Nat}

theorem equal_on_path (t : Tree m) (same : Agree (t.path x) x y) :
    t.eval x = t.eval y := by
  induction t with
  | leaf _ => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval, Tree.eval, ← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem _ hk))

theorem certificates_of_adaptive (ok : AdaptiveAtMost c R f n) :
    CertificatesAtMost c R f n := by
  obtain ⟨t, solves, within⟩ := ok
  intro x hx
  refine ⟨t.path x, within x hx, ?_⟩
  intro y hy agree
  rw [← solves x hx, ← solves y hy]
  exact equal_on_path t agree

namespace Compact

variable {a p H : Nat} {A W L Q : List (Fin m)} {B : Fin m}

private theorem pin (hx : Feasible c (totalX a H) x) (hy : Feasible c (totalX a H) y)
    (nd : Q.Nodup) (len : Q.length = a) (pos : ∀ i ∈ Q, 0 < x i)
    (same : Agree Q x y) (yes : decision c a p H W x = true) : x = y := by
  have off (i) (mi : i ∉ Q) : x i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro positive
    apply too_many hx (List.nodup_cons.mpr ⟨mi,nd⟩)
      (by rw [List.length_cons, len]; omega) _ yes
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact positive
    · exact pos k h
  have whole : total y ≤ (Q.map y).sum := by
    rw [← List.map_congr_left same, ← supported nd off, hx.2, hy.2]
    exact Nat.le_refl _
  funext i
  by_cases hi : i ∈ Q
  · exact same i hi
  exact (off i hi).trans (exhausted nd whole i hi).symm

theorem positive_certificate (hx : Feasible c (totalX a H) x)
    (nd : Q.Nodup) (len : Q.length = a) (pos : ∀ i ∈ Q, 0 < x i) :
    Certificate c (totalX a H) (decision c a p H W) x Q := by
  intro y hy same
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    rw [← pin hx hy nd len pos same yes]
    exact yes
  · intro yes
    have py (i) (hi : i ∈ Q) : 0 < y i := by rw [← same i hi]; exact pos i hi
    rw [← pin hy hx nd len py (fun i hi => (same i hi).symm) yes]
    exact yes

namespace Family

variable (fam : Family c a p H A W B L)
include fam

theorem certificate_max (n : Nat) :
    CertificatesAtMost c (totalX a H) (decision c a p H W) n ↔ a ≤ n := by
  refine ⟨cert_lower fam fam.classified, ?_⟩
  intro enough x hx
  have sub := List.take_sublist a (Match.positives x)
  have len := List.length_take_of_le (fam.enough_positives hx)
  exact ⟨_, Nat.le_trans (Nat.le_of_eq len) enough,
    positive_certificate hx (sub.nodup (positive_nd x)) len
      (fun _ hi => positive_mem.mp (sub.subset hi))⟩

theorem adaptive : AdaptiveMinimum c (totalX a H) (decision c a p H W) a :=
  ⟨adaptive_of_two_batch fam.two_batch, fun n ok =>
    (fam.certificate_max n).mp (certificates_of_adaptive ok)⟩

theorem two_batch_minimum : TwoBatchMinimum c (totalX a H) (decision c a p H W) a :=
  ⟨fam.two_batch, fun n ok => fam.adaptive.2 n (adaptive_of_two_batch ok)⟩

theorem active_length : (B :: (A ++ W)).length = a + p := by
  rw [List.length_cons, List.length_append, fam.lw]
  have := fam.la
  omega

theorem fixed : Minimum c (totalX a H) (decision c a p H W) (a + p) :=
  ⟨fun _ => fixed_lower fam fam.classified, _, fam.fixed_list, fam.active_length⟩

theorem active_high {i : Fin m} (hi : i ∈ B :: (A ++ W)) : 2 ≤ c i := by
  rw [List.mem_cons, List.mem_append] at hi
  rcases hi with rfl | ha | hw
  · rw [fam.cb]
    exact Nat.le_refl _
  · rw [fam.ca i ha]
    have := fam.high
    have := fam.wide
    omega
  · have := fam.cw i hw
    omega

theorem prefix_minimum {order : List (Fin m)} (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i)) :
    PrefixMinimum c (totalX a H) (decision c a p H W) order (a + p) := by
  have nd := perm.symm.nodup (List.nodup_finRange m)
  have length : a + p ≤ order.length := by
    rw [perm.length_eq, List.length_finRange, fam.dim]
    omega
  have included : (B :: (A ++ W)) ⊆ order.take (a + p) := by
    intro i hi
    apply Decidable.byContradiction
    intro miss
    have all := perm.mem_iff.mpr (List.mem_finRange i)
    rw [← List.take_append_drop (a + p) order] at all
    have last := (List.mem_append.mp all).resolve_left miss
    obtain ⟨j, hj, out⟩ := untouched (Q := (B :: (A ++ W)).erase i)
      ((List.take_sublist (a + p) order).nodup nd)
      (by rw [List.length_take_of_le length, List.length_erase_of_mem hi, fam.active_length]
          have := fam.two
          omega)
    have ji : j ≠ i := fun eq => miss (eq ▸ hj)
    have passive : j ∉ B :: (A ++ W) := fun h => out ((List.mem_erase_of_ne ji).mpr h)
    have jl : j ∈ L := by
      rcases fam.member j with ha | hw | eq | hl
      · exact False.elim (passive (by simp [ha]))
      · exact False.elim (passive (by simp [hw]))
      · exact False.elim (passive (by simp [eq]))
      · exact hl
    have := fam.cl j jl
    have := fam.active_high hi
    have := sorted.rel_of_mem_take_of_mem_drop hj last
    omega
  refine ⟨fun x y hx hy same => fam.fixed_list x y hx hy (fun i hi => same i (included hi)), ?_⟩
  intro k works
  have := fam.fixed.1 _ works
  rw [List.length_take] at this
  omega

end Family
end Compact

#print axioms certificates_of_adaptive
#print axioms Compact.Family.certificate_max
#print axioms Compact.Family.adaptive
#print axioms Compact.Family.two_batch_minimum
#print axioms Compact.Family.fixed
#print axioms Compact.Family.prefix_minimum

end Transfers
