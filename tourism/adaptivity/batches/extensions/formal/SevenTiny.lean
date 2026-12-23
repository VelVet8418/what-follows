import SevenPeakPlan
import SliceBound
namespace Transfers.SevenTight
variable {R : Nat} {c x y : Row 7} {V : Int} {i j : Fin 7}

theorem tiny_first (small : R ≤ 3) (hx : Feasible c R x) : AboveN x 3 (↑R-1) := by
  obtain ⟨W,p,_,lead⟩ := Capacity.leading_exists x (k:=3) (by decide) (by decide)
  refine ⟨W,lead.nd,lead.len,?_⟩
  have off (i) (hi : i ∉ W) : x i = 0 := by
    have low := lead.lo i hi
    have sub := Batch.subtotal_le (List.nodup_cons.mpr ⟨hi,lead.nd⟩) x
    have len := lead.len
    have bound := Six.sum_mono (fun _ => x p) x W lead.hi
    have := hx.2
    match W with
    | [a,b,d] =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub bound
      omega
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  rw [← Batch.total_supported lead.nd off,hx.2]
  omega

theorem tiny_spare (small : R ≤ 3) (hx : Feasible c R x) (hi : i ∉ core) (pos : 0 < x i)
    {E : List (Fin 7)} (len : E.length = 2) :
    ∃ k ∈ core, k ∉ E ∧ x k = 0 := by
  apply Classical.byContradiction
  intro bad
  have bound := Six.sum_mono (fun k => if k ∈ E then 0 else 1) x core (by
    intro k hk
    split
    · exact Nat.zero_le _
    next miss => exact Nat.pos_of_ne_zero (fun h => bad ⟨k,hk,miss,h⟩))
  have num : 3 ≤ (core.map (fun k => if k ∈ E then 0 else 1)).sum := by
    match E with
    | [a,b] => exact (by decide : ∀ a b : Fin 7,
        3 ≤ (core.map (fun k => if k ∈ [a,b] then 0 else 1)).sum) a b
    | [] | [_] | _::_::_::_ => simp at len
  have sub := Batch.subtotal_le (List.nodup_cons.mpr ⟨hi,by decide⟩) x
  simp only [List.map_cons,List.sum_cons] at sub
  have := hx.2
  omega

theorem Ordered.tiny_move (o : Ordered c) (small : R ≤ 3)
    (hx : Feasible c R x) (hy : Feasible c R y) (tr : Transfer i j x y)
    (hi : i ∉ core) (hj : j ∉ core)
    (pass : label c R V x = true) : label c R V y = true := by
  obtain ⟨_,W,nd,len,ok⟩ := voteN_true.mp pass
  apply voteN_true.mpr
  refine ⟨tiny_first small hy,?_⟩
  have good (k) (ne : k ≠ j) : other c x k ≤ other c y k := by
    unfold other
    by_cases e : k = i
    · subst k
      have := tr.loss
      omega
    rw [tr.off k e ne]; exact Nat.le_refl _
  by_cases mem : j ∈ W
  · have size : (W.erase j).length = 2 := by rw [List.length_erase_of_mem mem,len]
    obtain ⟨k,hk,miss,zero⟩ := tiny_spare small hx hi (by have := tr.loss; omega) size
    have same := Batch.transfer_agree tr hi hj k hk
    have ge := o.desc k j (Nat.le_trans
      (show k.val ≤ 4 from (by decide : ∀ t : Fin 7, t ∈ core → t.val ≤ 4) k hk)
      ((by decide : ∀ t : Fin 7, t ∉ core → 4 ≤ t.val) j hj))
    have replace : other c x j ≤ other c y k := by unfold other; omega
    have bound := Six.sum_mono (other c x) (other c y) (W.erase j)
      (fun t ht => good t (nd.mem_erase_iff.mp ht).1)
    refine ⟨k :: W.erase j,List.nodup_cons.mpr ⟨miss,nd.erase j⟩,
      by rw [List.length_cons,size],?_⟩
    rw [Batch.list_mass (other c x) mem] at ok
    simp only [List.map_cons,List.sum_cons]
    omega
  have bound := Six.sum_mono (other c x) (other c y) W (fun t ht => good t (fun e => mem (e ▸ ht)))
  exact ⟨W,nd,len,by omega⟩

theorem Ordered.tiny (o : Ordered c) (small : R ≤ 3) : Sufficient c R (label c R V) core := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨x,y,hx,hy,tr,ne⟩
  by_cases hi : i ∈ core
  · exact Or.inl hi
  by_cases hj : j ∈ core
  · exact Or.inr hj
  have rev : Transfer j i y x :=
    ⟨tr.distinct.symm,tr.gain,tr.loss,fun k a b => (tr.off k b a).symm⟩
  exact False.elim (ne (Bool.eq_iff_iff.mpr
    ⟨o.tiny_move small hx hy tr hi hj,o.tiny_move small hy hx rev hj hi⟩))

#print axioms Ordered.tiny
end Transfers.SevenTight
