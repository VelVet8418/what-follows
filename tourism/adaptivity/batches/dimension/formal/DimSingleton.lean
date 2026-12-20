import DimOverlap

/-!
# A single common position with one first-row unit
-/

namespace Transfers.Dimension

variable {m : Nat} {c z w : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W : List (Fin m)} {i j : Fin m}

namespace Corner

variable (p : Corner c z w R h k d u v E i j A s Y Z G U W)
include p

private theorem split_unit (large : 2 ≤ s)
    (strict : ∀ a, a ∉ i :: A → w a < s) : False := by
  obtain ⟨a,ha⟩ := p.common
  obtain ⟨b,hb⟩ := p.spareW
  obtain ⟨aa,ay⟩ := mem_seen.mp ha
  obtain ⟨be,ba,by'⟩ := (p.sh.parts.w b).mp hb
  have ai : a ∈ i :: A := List.mem_cons_of_mem _ aa
  have bi : b ≠ i := fun e => p.sh.st.frame.mi (e ▸ be)
  have bx : b ∉ i :: A := by simp [bi,ba]
  have ab : a ≠ b := fun e => ba (e ▸ aa)
  have wa := (p.sameY a ay).symm.trans (p.overlap a ha)
  have wb := (p.sameY b by').symm.trans (p.emptyW b hb)
  have cut := p.cut_plus
  obtain ⟨x,hx,tr⟩ := Batch.move_unit p.sh.hw ab (by omega)
    (by have := p.roomY b by'; omega)
  have above := (p.interior (.inr rfl) hx tr ay by').mpr cut.passes
  have sum := transfer_sum tr cut.nd
  rw [ite_eq_right bx,ite_eq_left ai] at sum
  have := cut.cap
  apply below_top (s := s-1) cut.nd cut.len _ _ _ above
  · omega
  · intro e he
    by_cases ea : e = a
    · subst e
      have := tr.loss
      omega
    rw [← tr.off e ea (fun h => bx (h ▸ he))]
    have := cut.high e he
    omega
  intro e he
  by_cases eb : e = b
  · subst e
    rw [tr.gain]
    omega
  rw [← tr.off e (fun h => he (h ▸ ai)) eb]
  have := strict e he
  omega

private theorem tie : ∃ e, e ∉ i :: A ∧ z e = s := by
  apply Classical.byContradiction
  intro no
  have cut := cross_cut p.sh.st.jump
  have lt (e) (he : e ∉ i :: A) : z e < s :=
    Nat.lt_of_le_of_ne (cut.low e he) (fun h => no ⟨e,he,h⟩)
  have lj := lt j (by simp [p.sh.st.frame.ij.symm,p.sh.st.jump.mj])
  have := p.sh.st.jump.pos
  apply p.split_unit (by omega)
  intro e he
  by_cases ej : e = j
  · subst e
    have := p.sh.tr.loss
    omega
  have ei : e ≠ i := fun eq => he (by simp [eq])
  rw [← p.sh.tr.off e ej ei]
  exact lt e he

theorem sole : (seen Y A).length = 1 := by
  have := p.geometry.1
  apply Decidable.byContradiction
  intro ne
  obtain ⟨a,ha⟩ := p.common
  obtain ⟨b,hb,ba⟩ := untouched (Q := [a]) (seen_nd (B := Y) p.sh.st.jump.nd)
    (by simp only [List.length_cons,List.length_nil]; omega)
  obtain ⟨e,ex,ze⟩ := p.tie
  obtain ⟨aa,ay⟩ := mem_seen.mp ha
  obtain ⟨bb,by'⟩ := mem_seen.mp hb
  have ax : a ∈ i :: A := List.mem_cons_of_mem _ aa
  have bx : b ∈ i :: A := List.mem_cons_of_mem _ bb
  have za := p.overlap a ha
  have zb := p.overlap b hb
  have ab : a ≠ b := fun eq => ba (by simp [eq])
  obtain ⟨x,hx,tr⟩ := Batch.move_unit p.sh.st.hz ab
    (by rw [za]; exact p.sh.st.positive) (by rw [zb]; exact p.roomY b by')
  have cut := cross_cut p.sh.st.jump
  have sum := transfer_sum tr cut.nd
  rw [ite_eq_left ax,ite_eq_left bx] at sum
  have xe := tr.off e (fun h => ex (h ▸ ax)) (fun h => ex (h ▸ bx))
  have loss := tr.loss
  have := cut.cap
  have old := cut_sum ax x
  apply cut.fails
  apply (p.interior (.inl rfl) hx tr ay by').mp
  refine ⟨e :: (i :: A).erase a,List.nodup_cons.mpr
    ⟨fun h => ex (List.mem_of_mem_erase h),cut.nd.erase a⟩,
    (List.perm_cons_erase ax).length_eq.symm.trans cut.len,?_⟩
  rw [List.map_cons,List.sum_cons]
  omega

theorem outside (a : Fin m) (ha : a ∉ i :: A) : a = j ∨ a ∈ W := by
  obtain ⟨nil,_,all⟩ := p.geometry.2 p.sole
  have aa : a ∉ A := fun e => ha (List.mem_cons_of_mem _ e)
  have ai : a ≠ i := fun h => ha (by simp [h])
  have mem := all.mem_iff.mpr (List.mem_finRange a)
  simp [ai,aa] at mem
  rcases mem with aj | ae
  · exact .inl aj
  have ay : a ∈ Y := by
    apply Decidable.byContradiction
    intro miss
    have h := (p.sh.parts.g a).mpr ⟨ae,aa,miss⟩
    simp [nil] at h
  exact .inr ((p.sh.parts.w a).mpr ⟨ae,aa,ay⟩)

theorem unit : s = 1 := by
  have := p.sh.st.positive
  apply Decidable.byContradiction
  intro ne
  apply p.split_unit (by omega)
  intro a ha
  rcases p.outside a ha with e | aw
  · subst a
    have := p.sh.tr.loss
    have := (cross_cut p.sh.st.jump).low j ha
    omega
  have ay := ((p.sh.parts.w a).mp aw).2.2
  rw [← p.sameY a ay,p.emptyW a aw]
  omega

end Corner

#print axioms Corner.sole
#print axioms Corner.unit

end Transfers.Dimension
