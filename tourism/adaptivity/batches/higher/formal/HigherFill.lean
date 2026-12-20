import HigherShortPlay

/-!
# Bounded allocations and changing witnesses
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c x y z : Row m} {R h k d s n : Nat} {u v : Int}
  {O Y V : List (Fin m)} {a b w : Fin m}

theorem no_repeat (nd : O.Nodup) (ny : Y.Nodup) (sep : ∀ a ∈ O, a ∉ Y) :
    (O ++ Y).Nodup :=
  List.nodup_append.mpr ⟨nd,ny,fun i hi _ hj eq => sep i hi (eq.symm ▸ hj)⟩

theorem on_full (nd : O.Nodup) (x : Row m) :
    total x = (O.map x).sum + ((free (List.finRange m) O).map x).sum := by
  have pm := partition_by nd (List.nodup_finRange m) (fun {_} _ => List.mem_finRange _)
  rw [total,← (pm.map x).sum_nat,List.map_append,List.sum_append]

theorem inside_sum {S : List (Fin m)} (nd : O.Nodup) (ns : S.Nodup)
    (sub : O ⊆ S) (x : Row m) : (O.map x).sum ≤ (S.map x).sum := by
  rw [← ((partition_by nd ns sub).map x).sum_nat,List.map_append,List.sum_append]
  exact Nat.le_add_right ..

theorem min_sum (low : ∀ a ∈ O, s ≤ x a) : O.length * s ≤ (O.map x).sum := by
  have le := mass_sum_le (x := fun _ => s) low
  simpa only [List.map_const',List.sum_replicate_nat] using le

theorem union_sum (miss : a ∉ O) (f : Row m) (t : Nat) :
    ((a :: O).map (answerAt f a t)).sum = t + (O.map f).sum := by
  have eq (b) (hb : b ∈ O) : answerAt f a t b = f b := by
    have ba : b ≠ a := fun e => miss (e ▸ hb)
    simp [answerAt,ba]
  rw [List.map_cons,List.sum_cons,List.map_congr_left eq]
  simp [answerAt]

theorem put_one (nd : O.Nodup) (fit : ∀ a ∈ O, z a ≤ c a)
    (miss : w ∉ O) (room : n ≤ c w) (sum : (O.map z).sum + n = R) :
    ∃ x, Feasible c R x ∧ Agree O z x ∧ x w = n ∧
      ∀ a, a ∉ O → a ≠ w → x a = 0 := by
  let x := answerAt (mix O (fun _ => 0) z) w n
  have same : Agree O z x := by
    intro a ha
    have ne : a ≠ w := fun e => miss (e ▸ ha)
    simp [x,answerAt,mix,ha,ne]
  have aw : x w = n := by simp [x,answerAt]
  have off (a) (ao : a ∉ O) (ne : a ≠ w) : x a = 0 := by simp [x,answerAt,mix,ne,ao]
  refine ⟨x,⟨?_,?_⟩,same,aw,off⟩
  · intro a
    by_cases ao : a ∈ O
    · rw [← same a ao]
      exact fit a ao
    by_cases eq : a = w
    · subst a
      rw [aw]
      exact room
    rw [off a ao eq]
    exact Nat.zero_le _
  have full : ∀ a, a ∉ w :: O → x a = 0 := by
    intro a ha
    simp at ha
    exact off a ha.2 ha.1
  rw [Compact.supported (List.nodup_cons.mpr ⟨miss,nd⟩) full,
    List.map_cons,List.sum_cons,aw,← List.map_congr_left same]
  omega

theorem only_sum (nd : Y.Nodup) (wy : w ∈ Y)
    (off : ∀ a ∈ Y, a ≠ w → x a = 0) : (Y.map x).sum = x w := by
  have zero (a) (ha : a ∈ Y.erase w) : x a = 0 :=
    off a (List.mem_of_mem_erase ha) (nd.mem_erase_iff.mp ha).1
  rw [cut_sum wy x,List.map_congr_left (g := fun _ => 0) zero]
  simp [List.map_const',List.sum_replicate_nat]

theorem exchange_above (tr : Transfer a b x y) (pass : AboveN x h u)
    (le : x a ≤ y b) : AboveN y h u := by
  obtain ⟨T,nd,len,gt⟩ := pass
  have delta := transfer_sum tr nd
  by_cases ta : a ∈ T
  · by_cases tb : b ∈ T
    · rw [ite_eq_left ta,ite_eq_left tb] at delta
      exact ⟨T,nd,len,by omega⟩
    have same (t) (ht : t ∈ T.erase a) : x t = y t :=
      tr.off t (nd.mem_erase_iff.mp ht).1 (fun eq => tb (eq ▸ List.mem_of_mem_erase ht))
    rw [cut_sum ta x,List.map_congr_left same] at gt
    exact ⟨b :: T.erase a,List.nodup_cons.mpr
      ⟨fun e => tb (List.mem_of_mem_erase e),nd.erase a⟩,
      (List.perm_cons_erase ta).length_eq.symm.trans len,by
        rw [List.map_cons,List.sum_cons]; omega⟩
  rw [ite_eq_right ta] at delta
  exact ⟨T,nd,len,by split at delta <;> omega⟩

namespace Fiber

def left (R : Nat) (z : Row m) (O : List (Fin m)) : Nat := R - (O.map z).sum

variable (p : Fiber c z R h k d s u v O Y b)
include p

theorem mass : (O.map z).sum + left R z O = R ∧ (h-d)*s ≤ left R z O := by
  obtain ⟨V,nv,_,gt⟩ := (p.pass z p.hz (fun _ _ => rfl)).1
  have le := Compact.list_le_total nv z
  rw [p.hz.2] at le
  have := p.sum
  unfold left
  omega

theorem positive : s ≤ left R z O := by
  have := p.short
  have := Nat.mul_le_mul_right s (show 1 ≤ h-d by omega)
  rw [Nat.one_mul] at this
  exact Nat.le_trans this p.mass.2

theorem offO (wy : w ∈ Y) : w ∉ O := fun e => p.sep w e wy

theorem at_least (wy : w ∈ Y) : s < c w :=
  p.large w (List.mem_append.mpr (.inr wy))

theorem lose (hx : Feasible c R x) (same : Agree O z x) (wo : w ∉ O)
    (space : x w < c w) :
    ∃ y, Feasible c R y ∧ Transfer b w x y ∧ ¬ PassN c h k u v y := by
  have xb := same b p.last
  have := p.high
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx (show b ≠ w from fun e => wo (e ▸ p.last))
    (by omega) space
  refine ⟨y,hy,tr,p.fail y hy ?_⟩
  intro a ao
  by_cases ab : a = b
  · subst a
    simp [answerAt]
    have := tr.loss
    omega
  simpa [answerAt,ab] using (same a ao).trans (tr.off a ab (fun e => wo (e ▸ ao)))

end Fiber

end Transfers.Higher
