import TriOriginExclude

/-!
# Comparing an alternative triple against W

A single substitution with capacity loss greater than K precludes a
witness. In the unit case it suffices to compare the actual second-row
entries, allowing ties.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

private theorem dominates (nd : W.Nodup) (len : W.length = 3) (ny : Y.Nodup)
    (ly : Y.length = 3) (le : ∀ i ∈ Y, i ∉ W → ∀ h ∈ W, x i ≤ x h) :
    (Y.map x).sum ≤ (W.map x).sum := by
  let f : Row m := fun i => if i ∈ Y ∨ i ∈ W then x i else 0
  have high (i) (hi : i ∈ W) : f i = x i := by simp [f,hi]
  have eq (i) (hi : i ∈ Y) : f i = x i := by simp [f,hi]
  have nonempty : W.map x ≠ [] := by
    intro empty
    have := congrArg List.length empty
    rw [List.length_map,len] at this
    contradiction
  obtain ⟨mem, low⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min nonempty)
  obtain ⟨a, ha, val⟩ := List.mem_map.mp mem
  rw [← List.map_congr_left eq, ← List.map_congr_left high]
  apply top_sum_le (s := x a) nd _ _ ny (ly.trans len.symm)
  · intro i hi
    rw [high i hi, val]
    exact low _ (List.mem_map_of_mem hi)
  · intro i miss
    by_cases iy : i ∈ Y
    · rw [eq i iy]
      exact le i iy miss a ha
    simp [f,iy,miss]

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem loss (fixed : Agree C x z) (nd : Y.Nodup) (len : Y.length = 3)
    (yes : v < (↑(Y.map (other c x)).sum : Int)) (iy : i ∈ Y) (_iw : i ∉ W)
    (hw : h ∈ W) (hy : h ∉ Y) : c h ≤ c i + K c v W := by
  have ny := List.nodup_cons.mpr
    ⟨fun e => hy (List.mem_of_mem_erase e), nd.erase i⟩
  have ly : (h :: Y.erase i).length = 3 := (List.perm_cons_erase iy).length_eq.symm.trans len
  have le (k) (hk : k ∈ h :: Y.erase i) (kw : k ∉ W) (a) (ha : a ∈ W) : c k ≤ c a := by
    have hit := (List.mem_cons.mp hk).resolve_left (fun e => kw (e.symm ▸ hw))
    exact Nat.le_of_lt (o.larger ha kw (o.exclude fixed nd len yes k (List.mem_of_mem_erase hit)))
  have := dominates o.norm.wd o.norm.lw ny ly le
  have := swap_sum iy h c
  have := o.norm.k_eq
  have := mass_sum_le (U := Y) (x := other c x) (y := c) (fun _ _ => Nat.sub_le _ _)
  omega

theorem missing (nd : Y.Nodup) (len : Y.length = 3) (iy : i ∈ Y) (iw : i ∉ W) :
    ∃ h ∈ W, h ∉ Y := by
  apply Classical.byContradiction
  intro none
  have sub : W ⊆ Y := fun {_} hw => Decidable.byContradiction fun h => none ⟨_,hw,h⟩
  exact iw ((perm_subset o.norm.wd nd sub (o.norm.lw.trans len.symm)).mem_iff.mpr iy)

theorem no_tail (fixed : Agree C x z) (nd : Y.Nodup) (len : Y.length = 3)
    (yes : v < (↑(Y.map (other c x)).sum : Int)) : ∀ i ∈ Y, i ∉ L := by
  intro i iy il
  have iw : i ∉ W := fun h => o.wl h il
  obtain ⟨h, hw, hy⟩ := o.missing nd len iy iw
  exact Nat.not_lt_of_ge (o.loss fixed nd len yes iy iw hw hy)
    (o.laws.gap_l o.norm h hw i il)

theorem alternative (fixed : Agree C x z) (nd : Y.Nodup) (len : Y.length = 3)
    (yes : v < (↑(Y.map (other c x)).sum : Int)) (iy : i ∈ Y) (iw : i ∉ W) :
    0 < reserve c R d u L t ∧ d = 3 := by
  obtain ⟨h, hw, hy⟩ := o.missing nd len iy iw
  have := o.loss fixed nd len yes iy iw hw hy
  have ic := o.exclude fixed nd len yes i iy
  have := o.gap hw iw (fun e => False.elim (ic e))
  have pos : 0 < reserve c R d u L t := by omega
  have := o.laws.reserve_zero o.norm
  have := o.setup.three
  exact ⟨pos, by
    by_cases gt : 3 < d
    · exact False.elim (Nat.ne_of_gt pos (o.laws.reserve_zero o.norm gt))
    omega⟩

theorem reject_unit (hx : Feasible c R x)
    (fixed : Agree C x z ∨ ∀ i ∈ C, z i ≤ t)
    (flat : ∀ h ∈ W, x h ≤ 1) (over : (W.map x).sum = K c v W + 1) :
    ¬ AboveN (other c x) 3 v := by
  rintro ⟨Y, nd, len, yes⟩
  have le (i) (iy : i ∈ Y) (iw : i ∉ W) (h) (hw : h ∈ W) :
      other c x i ≤ other c x h := by
    have weak (ic : i ∈ C) : z i ≤ t := fixed.elim
      (fun eq => False.elim (o.exclude eq nd len yes i iy ic)) (fun all => all i ic)
    have := o.gap hw iw weak
    have := o.norm.reserve_le o.setup
    have := flat h hw
    unfold other
    omega
  have := dominates o.norm.wd o.norm.lw nd len le
  have := o.norm.k_eq
  have := sum_other hx W
  omega

#print axioms alternative
#print axioms reject_unit

end Transfers.Triple.Origin
