import TriTail

/-!
# The witness triple and the two best remaining capacities

A witness outside the first five would allow a replacement. Comparing the
two unions with the same witness then cancels its capacity contribution.
-/

namespace Transfers.Triple

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

theorem first_five (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) : W ⊆ E.take 5 := by
  intro i hi
  apply Decidable.byContradiction
  intro miss
  have he := n.we hi
  rw [← List.take_append_drop 5 E] at he
  have later := (List.mem_append.mp he).resolve_left miss
  obtain ⟨j, hj, out⟩ := untouched (Q := A ++ W.erase i) ((List.take_sublist 5 E).nodup s.nd)
    (by rw [List.length_take_of_le s.five, List.length_append, n.la,
          List.length_erase_of_mem hi, n.lw]; decide)
  have ji : j ≠ i := fun eq => miss (eq ▸ hj)
  have jw : j ∉ W := fun h => out (List.mem_append_right _ ((List.mem_erase_of_ne ji).mpr h))
  have ja : j ∉ A := fun h => out (List.mem_append_left _ h)
  have := up.gap n hi ((List.take_sublist 5 E).subset hj) jw (fun h => False.elim (ja h))
  have := n.reserve_le s
  have := s.sorted.rel_of_mem_take_of_mem_drop hj later
  omega

private theorem five_dominate (s : Setup c R d u v E p L) (nd : X.Nodup)
    (len : X.length = 5) : (X.map c).sum ≤ ((E.take 5).map c).sum := by
  have size := List.length_take_of_le s.five
  have nonempty : (E.take 5).map c ≠ [] := by
    intro empty
    have := congrArg List.length empty
    rw [List.length_map, size] at this
    contradiction
  obtain ⟨mem, low⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min nonempty)
  obtain ⟨a, ha, val⟩ := List.mem_map.mp mem
  apply top_sum_le (s := c a) ((List.take_sublist 5 E).nodup s.nd) _ _ nd (len.trans size.symm)
  · intro i hi
    rw [val]
    exact low _ (List.mem_map_of_mem hi)
  · intro i miss
    by_cases he : i ∈ E
    · rw [← List.take_append_drop 5 E] at he
      exact s.sorted.rel_of_mem_take_of_mem_drop ha ((List.mem_append.mp he).resolve_left miss)
    exact s.dom a ((List.take_sublist 5 E).subset ha) i he

theorem top_pair (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) :
    ∃ D, (D ++ W).Perm (E.take 5) ∧ (A.map c).sum ≤ (D.map c).sum := by
  let D := rest (E.take 5) W
  have perm : (D ++ W).Perm (E.take 5) :=
    List.perm_append_comm.trans (detached ((List.take_sublist 5 E).nodup s.nd) n.wd
      (first_five s up n))
  have dom := five_dominate s (append_nd n.ad n.wd n.aw)
    (by rw [List.length_append, n.la, n.lw])
  rw [← (perm.map c).sum_nat, List.map_append, List.map_append, List.sum_append,
    List.sum_append] at dom
  exact ⟨D,perm,by omega⟩

#print axioms first_five
#print axioms top_pair

end Transfers.Triple
