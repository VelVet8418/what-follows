import TriEnlarge

/-!
# Reducing a competing witness to one replacement

If Y is another eligible triple, replace a smallest member of W by a
member of Y outside W. The new sum is at least the smaller original sum.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

theorem adjacent (nd : W.Nodup) (len : W.length = 3) (yd : Y.Nodup) (ly : Y.length = 3)
    (diff : ¬ Y.Perm W) (c : Row m) :
    ∃ a ∈ W, ∃ b ∈ Y, b ∉ W ∧
      min (W.map c).sum (Y.map c).sum ≤ ((b :: W.erase a).map c).sum := by
  have ne : W.map c ≠ [] := by intro e; have := congrArg List.length e; simp [len] at this
  obtain ⟨b,by',bw⟩ : ∃ b ∈ Y, b ∉ W := by
    apply Classical.byContradiction
    intro none
    exact diff (perm_subset yd nd
      (fun {_} h => Decidable.byContradiction fun e => none ⟨_,h,e⟩) (ly.trans len.symm))
  obtain ⟨hmin,lo⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne)
  obtain ⟨a,aw,eq⟩ := List.mem_map.mp hmin
  have small (i) (hi : i ∈ W) : c a ≤ c i := by
    rw [eq]
    exact lo _ (List.mem_map_of_mem hi)
  by_cases large : ∃ j ∈ Y, j ∉ W ∧ c a ≤ c j
  · obtain ⟨j,jy,jw,high⟩ := large
    refine ⟨a,aw,j,jy,jw,?_⟩
    have := swap_sum aw j c
    omega
  refine ⟨a,aw,b,by',bw,?_⟩
  let x : Row m := fun i => if i ∈ W ∨ i ∈ Y then c i else 0
  have left (i) (hi : i ∈ W.erase a) : x i = c i := by
    simp [x,List.mem_of_mem_erase hi]
  have right (i) (hi : i ∈ Y.erase b) : x i = c i := by
    simp [x,List.mem_of_mem_erase hi]
  have low (i) (hi : i ∈ W.erase a) : c a ≤ x i := by
    rw [left i hi]
    exact small i (List.mem_of_mem_erase hi)
  have high (i) (hi : i ∉ W.erase a) : x i ≤ c a := by
    by_cases ia : i = a
    · simp [x,ia,aw]
    have iw : i ∉ W := fun h => hi ((List.mem_erase_of_ne ia).mpr h)
    by_cases iy : i ∈ Y
    · have less : ¬ c a ≤ c i := fun e => large ⟨i,iy,iw,e⟩
      simp [x,iy]
      omega
    simp [x,iw,iy]
  have h := top_sum_le (nd.erase a) low high (yd.erase b) (by
    rw [List.length_erase_of_mem aw,List.length_erase_of_mem by',len,ly])
  rw [List.map_congr_left left,List.map_congr_left right] at h
  rw [List.map_cons,List.sum_cons,Batch.list_mass c by']
  omega

structure Alternative (c : Row m) (R d : Nat) (u v : Int)
    (E L W C : List (Fin m)) (t : Nat) (p a b : Fin m) : Prop where
  aw : a ∈ W
  be : b ∈ p :: E
  bw : b ∉ W
  bc : b ∉ C
  cap : v + (↑(reserve c R d u L t) : Int) < ↑((b :: W.erase a).map c).sum

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

theorem placed (hi : i ∈ W) (bound : reserve c R d u L t ≤ t) :
    ∃ x, Layout c R v p L A W α t x ∧ x i = 0 ∧
      ((W.erase i).map x).sum = reserve c R d u L t := by
  have len : (W.erase i).length = 2 := by rw [List.length_erase_of_mem hi,n.lw]
  obtain ⟨r,eq,lim,off⟩ := Batch.allocate_flat (t := t) (n.wd.erase i)
    (show reserve c R d u L t ≤ (W.erase i).length * t by rw [len]; omega)
  have ri := off i n.wd.not_mem_erase
  have sum : (W.map r).sum = reserve c R d u L t := by
    rw [Batch.list_mass r hi,ri,eq,Nat.zero_add]
  have small (j) (hj : j ∈ W) : r j ≤ t := by
    by_cases ji : j = i
    · rw [ji,ri]
      exact Nat.zero_le _
    exact lim j ((List.mem_erase_of_ne ji).mpr hj)
  obtain ⟨x,l,same⟩ := n.layout s (n.j_eq s) n.v_lt small
    (by rw [sum]; exact n.reserve_le s) (by rw [sum]; exact n.reserve_total s)
    (by rw [sum]; unfold reserve; omega)
  exact ⟨x,l,(same i hi).trans ri,by
    rw [List.map_congr_left (g := r) (fun k hk => same k (List.mem_of_mem_erase hk)),eq]⟩

end Normal

#print axioms adjacent
#print axioms Normal.placed

end Transfers.Triple
