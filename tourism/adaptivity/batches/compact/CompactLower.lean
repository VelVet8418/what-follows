import CompactSupport

/-!
# Lower bounds from unit transfers in the compact family

Fill one column j of B :: W and leave a deficit c j - 1 in a prescribed
column i of A. Moving a unit into an empty column adds a positive entry.
Moving a unit inside A can instead split the deficit and defeat the test.
-/

namespace Transfers.Compact

variable {m a p H n : Nat} {c x : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

/-- Every occupied column stays positive after losing one unit. -/
structure Concentrated (c x : Row m) (A : List (Fin m)) (i j : Fin m) : Prop where
  deficit : other c x i + 1 = c j
  full : ∀ k ∈ A, k ≠ i → x k = c k
  filled : x j = c j
  empty : ∀ k, k ∉ j :: A → x k = 0
  large : ∀ k ∈ j :: A, 2 ≤ x k
  left : residual c x A = c j

private theorem outside_A (f : Family c a p H A W B L) (hj : j ∈ B :: W) : j ∉ A :=
  fun ha => (List.mem_cons.mp hj).elim (f.ab ha) (f.aw ha)

/-- The occupied outside column and the location of the deficit are both free. -/
theorem concentrate (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (hi : i ∈ A) (hj : j ∈ B :: W) :
    ∃ x, Feasible c (totalX a H) x ∧ decision c a p H W x = true ∧
      Concentrated c x A i j := by
  have ja := outside_A f hj
  have ji : j ≠ i := fun e => ja (e.symm ▸ hi)
  have lo : 2 ≤ c j := by
    rcases List.mem_cons.mp hj with rfl | hw
    · exact Nat.le_of_eq f.cb.symm
    · have := f.cw j hw
      omega
  have up := f.outside ja
  have wide := f.wide
  have ci := f.ca i hi
  let x : Row m := fun k =>
    if k = i then c i - (c j - 1) else if k ∈ j :: A then c k else 0
  have xi : x i = c i - (c j - 1) := by simp [x]
  have deficit : other c x i + 1 = c j := by unfold other; omega
  have full (k) (hk : k ∈ A) (ki : k ≠ i) : x k = c k := by simp [x, ki, hk]
  have filled : x j = c j := by simp [x, ji]
  have empty (k) (hk : k ∉ j :: A) : x k = 0 := by
    have ki : k ≠ i := fun e => hk (e.symm ▸ List.mem_cons_of_mem j hi)
    simp only [x, ite_eq_right ki, ite_eq_right hk]
  have large (k) (hk : k ∈ j :: A) : 2 ≤ x k := by
    rcases List.mem_cons.mp hk with rfl | ha
    · omega
    by_cases ki : k = i
    · rw [ki]
      omega
    rw [full k ha ki, f.ca k ha]
    omega
  have left : residual c x A = c j := by
    have flat (k) (hk : k ∈ A.erase i) : other c x k = 0 := by
      obtain ⟨ki, ha⟩ := f.ad.mem_erase_iff.mp hk
      rw [other, full k ha ki, Nat.sub_self]
    rw [residual, Batch.list_mass _ hi, sum_zero flat, Nat.add_zero, deficit]
  have bound (k) : x k ≤ c k := by
    by_cases ki : k = i
    · rw [ki, xi]
      exact Nat.sub_le _ _
    simp only [x, ite_eq_right ki]
    split <;> omega
  have hx : Feasible c (totalX a H) x := by
    refine ⟨bound, ?_⟩
    rw [supported (List.nodup_cons.mpr ⟨ja, f.ad⟩) empty, List.map_cons, List.sum_cons, filled]
    have := mass_other_sum (U := A) (fun k _ => bound k)
    have := f.mass_A
    unfold residual at left
    omega
  refine ⟨x, hx, (test x hx).mpr ?_, deficit, full, filled, empty, large, left⟩
  rcases List.mem_cons.mp hj with rfl | hw
  · exact .inr (.inl ⟨left.trans f.cb, filled.trans f.cb⟩)
  · exact .inr (.inr ⟨j, hw, left.symm, filled.trans left.symm, i, hi, deficit.trans left.symm⟩)

/-- Split the sole nonzero deficit between two members of A. -/
private theorem split_deficit (f : Family c a p H A W B L)
    (test : Classified c a p H A W B) (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    Edge c (totalX a H) (decision c a p H W) i j := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ f.nw
  obtain ⟨x, hx, yes, z⟩ := concentrate f test hj (List.mem_cons_of_mem B hw)
  have cw := (f.cw w hw).1
  have less := z.deficit
  unfold other at less
  have xi := z.full i hi ij
  have high := z.large i (List.mem_cons_of_mem w hi)
  obtain ⟨y, hy, tr⟩ := Batch.move_unit hx ij (by omega) (by omega)
  refine ⟨x, y, hx, hy, tr, ?_⟩
  intro eq
  have wa : w ∉ A := fun h => f.aw h hw
  have yw : y w = c w := (tr.off w (fun e => wa (e.symm ▸ hi))
    (fun e => wa (e.symm ▸ hj))).symm.trans z.filled
  have rem := f.residual_bound hy wa
  rcases (test y hy).mp (eq.symm.trans yes) with one | ⟨two, _⟩ | ⟨_, _, _, _, k, hk, all⟩
  · omega
  · omega
  unfold other at all
  by_cases ki : k = i
  · subst k
    have := tr.loss
    omega
  by_cases kj : k = j
  · subst k
    have := tr.gain
    omega
  have := (tr.off k ki kj).symm.trans (z.full k hk kj)
  omega

/-- A move to a new column keeps all the old ones occupied. -/
private theorem spill (f : Family c a p H A W B L) (hx : Feasible c (totalX a H) x)
    (z : Concentrated c x A k w) (hw : w ∈ B :: W)
    (hi : i ∈ w :: A) (hj : j ∉ w :: A) :
    ∃ y, Feasible c (totalX a H) y ∧ Transfer i j x y ∧ decision c a p H W y ≠ true := by
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have big := z.large i hi
  obtain ⟨y, hy, tr⟩ := Batch.move_unit hx ij (by omega)
    (by rw [z.empty j hj]; exact f.pos j)
  refine ⟨y, hy, tr, ?_⟩
  have nd : (j :: w :: A).Nodup :=
    List.nodup_cons.mpr ⟨hj, List.nodup_cons.mpr ⟨outside_A f hw, f.ad⟩⟩
  apply too_many hy nd (by rw [List.length_cons, List.length_cons, f.la]; omega)
  intro t ht
  rcases List.mem_cons.mp ht with rfl | old
  · rw [tr.gain]
    omega
  by_cases ti : t = i
  · rw [ti]
    have := tr.loss
    omega
  have tj : t ≠ j := fun e => hj (e ▸ old)
  rw [← tr.off t ti tj]
  have := z.large t old
  omega

private theorem spill_edge (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (hk : k ∈ A) (hw : w ∈ B :: W) (hi : i ∈ w :: A) (hj : j ∉ w :: A) :
    Edge c (totalX a H) (decision c a p H W) i j := by
  obtain ⟨x, hx, yes, z⟩ := concentrate f test hk hw
  obtain ⟨y, hy, tr, no⟩ := spill f hx z hw hi hj
  exact ⟨x, y, hx, hy, tr, fun eq => no (eq.symm.trans yes)⟩

private theorem edge_A (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (hi : i ∈ A) (ij : i ≠ j) : Edge c (totalX a H) (decision c a p H W) i j := by
  by_cases hj : j ∈ A
  · exact split_deficit f test hi hj ij
  obtain ⟨w, hw, jw⟩ : ∃ w ∈ B :: W, j ≠ w := by
    by_cases jb : j = B
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ f.nw
      exact ⟨w, List.mem_cons_of_mem _ hw, jb ▸ (f.wb hw).symm⟩
    exact ⟨B, List.mem_cons_self, jb⟩
  exact spill_edge f test hi hw (List.mem_cons_of_mem _ hi) (by simp [jw, hj])

/-- Any two distinct columns form a changing edge if the first is outside L. -/
theorem active_edge (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (hi : i ∈ B :: (A ++ W)) (ij : i ≠ j) :
    Edge c (totalX a H) (decision c a p H W) i j := by
  by_cases ia : i ∈ A
  · exact edge_A f test ia ij
  by_cases ja : j ∈ A
  · exact (edge_A f test ja ij.symm).symm
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ f.na
  have iw : i ∈ B :: W := by simpa [ia] using hi
  exact spill_edge f test hk iw List.mem_cons_self (by simp [ij.symm, ja])

/-- A shorter list misses an active column and at least one more column. -/
theorem fixed_lower (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (works : Sufficient c (totalX a H) (decision c a p H W) Q) : a + p ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  have absent : B ∉ A ++ W := fun h => (List.mem_append.mp h).elim
    (fun ha => f.ab ha rfl) (fun hw => f.wb hw rfl)
  have nd := List.nodup_cons.mpr ⟨absent, f.nd_aw⟩
  obtain ⟨i, hi, mi⟩ := untouched (Q := Q) nd (by
    rw [List.length_cons, List.length_append, f.lw]
    have := f.la
    omega)
  obtain ⟨j, _, miss⟩ := untouched (Q := i :: Q) (List.nodup_finRange m) (by
    rw [List.length_cons, List.length_finRange]
    have := f.dim
    have := List.length_pos_iff.mpr f.nl
    omega)
  rw [List.mem_cons, not_or] at miss
  have edge := active_edge f test hi (Ne.symm miss.1)
  exact miss.2 ((sufficient_iff_covers.mp works i j edge).resolve_left mi)

/-- A short certificate at the B pattern misses an occupied column and an empty
member of W. A unit transfer between them preserves the observed entries. -/
theorem cert_lower (f : Family c a p H A W B L) (test : Classified c a p H A W B)
    (ok : CertificatesAtMost c (totalX a H) (decision c a p H W) n) : a ≤ n := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ f.na
  have hb : B ∈ B :: W := List.mem_cons_self
  obtain ⟨x, hx, yes, z⟩ := concentrate f test hk hb
  obtain ⟨Q, len, cert⟩ := ok x hx
  apply Nat.le_of_not_gt
  intro short
  have nd := List.nodup_cons.mpr ⟨outside_A f hb, f.ad⟩
  obtain ⟨i, hi, mi⟩ := untouched (Q := Q) nd (by rw [List.length_cons, f.la]; omega)
  obtain ⟨j, hj, mj⟩ := untouched (Q := Q) f.wd (by rw [f.lw]; have := f.ap; omega)
  have out : j ∉ B :: A := fun h => (List.mem_cons.mp h).elim (f.wb hj) (fun ha => f.aw ha hj)
  obtain ⟨y, hy, tr, no⟩ := spill f hx z hb hi out
  exact no ((cert y hy (Batch.transfer_agree tr mi mj)).symm.trans yes)

#print axioms concentrate
#print axioms active_edge
#print axioms fixed_lower
#print axioms cert_lower

end Transfers.Compact
