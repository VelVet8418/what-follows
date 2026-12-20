import Family
import PairTools

/-!
# Prescribed full and empty columns in the matching family

A list of full columns whose capacities sum to the required total
determines a feasible row. For the candidate pattern one may require a
particular full column while excluding an arbitrary other candidate,
also in the boundary case a = p = q.
-/

namespace Transfers.Match

variable {m : Nat} {c : Row m} {a p q n : Nat} {o i j : Fin m}
  {H B U V : List (Fin m)}

/-- Select n distinct places, including i. -/
theorem select_marked (nd : V.Nodup) (hi : i ∈ V) (pos : 0 < n) (size : n ≤ V.length) :
    ∃ S : List (Fin m), S.Nodup ∧ S.length = n ∧ S ⊆ V ∧ i ∈ S := by
  let D := (V.erase i).take (n - 1)
  have sub : D ⊆ V.erase i := (List.take_sublist _ _).subset
  have fresh : i ∉ D := fun h => nd.not_mem_erase (sub h)
  have ndD : D.Nodup := (List.take_sublist _ _).nodup (nd.erase i)
  refine ⟨i :: D, List.nodup_cons.mpr ⟨fresh, ndD⟩, ?_, ?_, List.mem_cons_self⟩
  · rw [List.length_cons, List.length_take, List.length_erase_of_mem hi]
    omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | hd
    · exact hi
    · exact List.mem_of_mem_erase (sub hd)

private theorem block_nd (fam : Family c a p q o H B U) : H.Nodup ∧ B.Nodup := by
  have nd : ((H ++ B) ++ U).Nodup := by
    simpa only [List.append_assoc] using (List.nodup_cons.mp fam.nd).2
  obtain ⟨nh, nb, _⟩ := List.nodup_append.mp (List.nodup_append.mp nd).1
  exact ⟨nh, nb⟩

theorem Family.pick_high (fam : Family c a p q o H B U) (hi : i ∈ H) :
    ∃ S : List (Fin m), S.Nodup ∧ S.length = a ∧ S ⊆ H ∧ i ∈ S :=
  select_marked (block_nd fam).1 hi (by have := fam.two; omega) (by rw [fam.lh]; exact fam.ap)

/-- Pick a - 1 candidates, including i unless it is the distinguished
column, and always excluding j. -/
theorem Family.pick_chosen (fam : Family c a p q o H B U) (hi : i ∈ o :: B) (ne : i ≠ j) :
    ∃ S : List (Fin m), S.Nodup ∧ S.length + 1 = a ∧ S ⊆ B ∧ i ∈ o :: S ∧ j ∉ S := by
  have nd := (block_nd fam).2
  have two := fam.two
  have size : a - 1 ≤ (B.erase j).length := by
    have := fam.ap
    have := fam.pq
    by_cases hj : j ∈ B
    · rw [List.length_erase_of_mem hj, fam.lb]
      omega
    · rw [List.erase_of_not_mem hj, fam.lb]
      omega
  obtain ⟨b, hb, mark⟩ : ∃ b ∈ B.erase j, i = o ∨ i = b := by
    rcases List.mem_cons.mp hi with io | ib
    · have nonempty : B.erase j ≠ [] := by
        intro e
        rw [e, List.length_nil] at size
        omega
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨b, hb, .inl io⟩
    · exact ⟨i, (List.mem_erase_of_ne ne).mpr ib, .inr rfl⟩
  obtain ⟨S, ns, len, sub, bs⟩ := select_marked (nd.erase j) hb (by omega) size
  refine ⟨S, ns, by omega, (fun {_} h => List.mem_of_mem_erase (sub h)), ?_,
    fun h => nd.not_mem_erase (sub h)⟩
  rcases mark with io | ib
  · exact List.mem_cons.mpr (.inl io)
  · exact List.mem_cons.mpr (.inr (ib.symm ▸ bs))

/-- Fill the selected columns to capacity and leave the rest empty. -/
theorem fill_support (nd : V.Nodup) (sum : (V.map c).sum = totalX a) :
    ∃ x, Feasible c (totalX a) x ∧ (∀ t ∈ V, x t = c t) ∧ ∀ t, t ∉ V → x t = 0 := by
  let x : Row m := fun t => if t ∈ V then c t else 0
  have full : ∀ t ∈ V, x t = c t := by intro t ht; simp [x, ht]
  have zero : ∀ t, t ∉ V → x t = 0 := by intro t ht; simp [x, ht]
  refine ⟨x, ⟨?_, ?_⟩, full, zero⟩
  · intro t
    by_cases ht : t ∈ V <;> simp [x, ht]
  · have outside : ∀ t ∈ (List.finRange m).filter (fun t => !decide (t ∈ V)), x t = 0 :=
      fun t ht => zero t (by simpa using ht)
    rw [total_eq_partial_add nd, List.map_congr_left full, sum,
        List.map_congr_left (g := fun _ => 0) outside]
    simp [List.map_const', List.sum_replicate_nat]

#print axioms Family.pick_high
#print axioms Family.pick_chosen
#print axioms fill_support

end Transfers.Match
