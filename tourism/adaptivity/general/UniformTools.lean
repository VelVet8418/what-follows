import SingleBase

/-!
# Rearranging equal-capacity positions

A permutation of the values within a group of equal-capacity positions
preserves feasibility and both peak tests. The selected locations of the
two witnesses may change independently.
-/

namespace Transfers.Uniform

variable {m : Nat} {c z r x y : Row m} {R h k s t b : Nat} {u v : Int}
variable {V K : List (Fin m)} {i j p q : Fin m}

theorem cut_of_cross (cross : Cross c z h u i j V s) : One.Cut z h s u (i :: V) := by
  refine ⟨List.nodup_cons.mpr ⟨cross.mi, cross.nd⟩, cross.len, ?_, ?_, ?_⟩
  · simpa only [List.map_cons, List.sum_cons] using cross.cap
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact cross.low
    · exact cross.high a h
  · intro a ha
    rw [List.mem_cons, not_or] at ha
    exact cross.small a ha.1 ha.2

private theorem split_universe (nd : V.Nodup) :
    ∃ D : List (Fin m), (V ++ D).Perm (List.finRange m) ∧ ∀ a ∈ D, a ∉ V := by
  let D := (List.finRange m).filter (fun k => !decide (k ∈ V))
  have ndD : D.Nodup := List.filter_sublist.nodup (List.nodup_finRange m)
  have off : ∀ a ∈ D, a ∉ V := by simp [D]
  have ndAll : (V ++ D).Nodup := List.nodup_append.mpr
    ⟨nd, ndD, fun a ha b hb e => off b hb (e ▸ ha)⟩
  refine ⟨D, ?_, off⟩
  rw [List.perm_ext_iff_of_nodup ndAll (List.nodup_finRange m)]
  intro a
  by_cases ha : a ∈ V <;> simp [D, ha]

private theorem complete_perm (nd : V.Nodup)
    (off : ∀ a, a ∉ V → x a = y a) (vals : (V.map x).Perm (V.map y)) :
    ((List.finRange m).map x).Perm ((List.finRange m).map y) := by
  obtain ⟨D, split, away⟩ := split_universe nd
  have same : D.map x = D.map y := List.map_congr_left fun a ha => off a (away a ha)
  apply (split.map x).symm.trans
  apply List.Perm.trans _ (split.map y)
  rw [List.map_append, List.map_append, same]
  exact vals.append_right _

private theorem carry_above
    (perm : ((List.finRange m).map x).Perm ((List.finRange m).map y))
    (win : AboveN x h u) : AboveN y h u := by
  obtain ⟨X, nd, len, sum⟩ := win
  obtain ⟨D, split, _⟩ := split_universe nd
  have all := perm.symm.trans (split.map x).symm
  rw [List.map_append] at all
  obtain ⟨Y, T, loc, vals, _⟩ := split_values all
  have ndY := (List.nodup_append.mp (loc.symm.nodup (List.nodup_finRange m))).1
  have lenY := congrArg List.length vals
  simp only [List.length_map] at lenY
  exact ⟨Y, ndY, lenY.trans len, by rw [vals]; exact sum⟩

private theorem carry_vote (nd : V.Nodup) (flat : ∀ a ∈ V, c a = b)
    (off : ∀ a, a ∉ V → x a = y a) (vals : (V.map x).Perm (V.map y)) :
    voteN c h k u v x = voteN c h k u v y := by
  have xperm := complete_perm nd off vals
  have comp (w : Row m) :
      V.map (other c w) = (V.map w).map (fun n => b - n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    simp [other, flat a ha]
  have away (a : Fin m) (ha : a ∉ V) : other c x a = other c y a := by
    simp [other, off a ha]
  have vperm : (V.map (other c x)).Perm (V.map (other c y)) := by
    rw [comp, comp]
    exact vals.map _
  have yperm := complete_perm nd away vperm
  rw [Bool.eq_iff_iff, voteN_true, voteN_true]
  exact and_congr ⟨carry_above xperm, carry_above xperm.symm⟩
    ⟨carry_above yperm, carry_above yperm.symm⟩

/-- Fill p,q to make the values on V a permutation of z. -/
theorem fill_order (hz : Feasible c R z) (nd : V.Nodup) (flat : ∀ a ∈ V, c a = b)
    (places : (p :: q :: K).Perm V) (vals : (V.map z).Perm (s :: t :: K.map r))
    (off : ∀ a, a ∉ V → r a = z a) (h k : Nat) (u v : Int) :
    ∃ x, Feasible c R x ∧ voteN c h k u v x = voteN c h k u v z ∧
      ∀ a, a ≠ p → a ≠ q → x a = r a := by
  have distinct := places.symm.nodup nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at distinct
  let x : Row m := fun a => if a = p then s else if a = q then t else r a
  have xp : x p = s := by simp [x]
  have xq : x q = t := by simp [x, Ne.symm distinct.1.1]
  have free : ∀ a, a ≠ p → a ≠ q → x a = r a := by
    intro a ap aq
    simp [x, ap, aq]
  have suffix : K.map x = K.map r := List.map_congr_left fun a ha =>
    free a (fun e => distinct.1.2 (e ▸ ha)) (fun e => distinct.2.1 (e ▸ ha))
  have values : (V.map x).Perm (V.map z) := by
    apply (places.map x).symm.trans
    rw [List.map_cons, List.map_cons, xp, xq, suffix]
    exact vals.symm
  have fixed : ∀ a, a ∉ V → x a = z a := by
    intro a ha
    apply Eq.trans _ (off a ha)
    rw [← places.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at ha
    exact free a ha.1 ha.2.1
  refine ⟨x, ⟨?_, (total_eq_of_partial_perm nd fixed values).trans hz.2⟩,
    carry_vote nd flat fixed values, free⟩
  intro a
  by_cases ha : a ∈ V
  · obtain ⟨w, hw, he⟩ := List.mem_map.mp
      (values.mem_iff.mp (List.mem_map_of_mem (f := x) ha))
    rw [← he, flat a ha, ← flat w hw]
    exact hz.1 w
  · rw [fixed a ha]
    exact hz.1 a

/-- The last entry in the reply list is assigned to an unasked position. -/
theorem last_free {A C : List (Fin m)} {L : List Nat}
    (nonempty : C ≠ []) (vals : (A ++ C).map r = L ++ [s]) :
    ∃ q ∈ C, r q = s := by
  have endpos : ∃ F q, C = F ++ [q] := by
    clear vals
    induction C with
    | nil => contradiction
    | cons q C ih =>
      by_cases e : C = []
      · exact ⟨[], q, by simp [e]⟩
      · obtain ⟨F, a, eq⟩ := ih e
        exact ⟨q :: F, a, by simp [eq]⟩
  obtain ⟨F, q, eq⟩ := endpos
  refine ⟨q, by simp [eq], ?_⟩
  rw [eq, ← List.append_assoc, List.map_append] at vals
  have rev := congrArg List.reverse vals
  simp at rev
  exact rev.1

#print axioms fill_order
#print axioms last_free

end Transfers.Uniform
