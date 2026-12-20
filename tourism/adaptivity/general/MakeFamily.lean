import Family

/-!
# Concrete capacities for the matching examples

Use the first column as the distinguished one. From the remaining
ordered list take p high columns, then q candidates. The last p places
are unit columns. All of these choices are computable.
-/

namespace Transfers.Match

private theorem not_empty (p q : Nat) : List.finRange (1 + p + q + p) ≠ [] := by
  intro eq
  have := congrArg List.length eq
  rw [List.length_finRange, List.length_nil] at this
  omega

/-- One capacity 2a, followed by p copies of a+1, q copies of a,
and p copies of 1, in natural index order. -/
def matching_capacity (a p q : Nat) : Row (1 + p + q + p) :=
  let L := List.finRange (1 + p + q + p)
  let o := L.head (not_empty p q)
  let H := L.tail.take p
  let B := (L.tail.drop p).take q
  fun t => if t = o then 2 * a else if t ∈ H then a + 1 else if t ∈ B then a else 1

theorem matching_layout (a p q : Nat) (two : 2 ≤ a) (ap : a ≤ p) (pq : p ≤ q) :
    ∃ o H B U, Family (matching_capacity a p q) a p q o H B U := by
  let L := List.finRange (1 + p + q + p)
  let o := L.head (not_empty p q)
  let H := L.tail.take p
  let B := (L.tail.drop p).take q
  let U := (L.tail.drop p).drop q
  have flat : o :: (H ++ (B ++ U)) = L := by
    unfold H B U
    rw [List.take_append_drop, List.take_append_drop]
    exact List.cons_head_tail (not_empty p q)
  have nd : (o :: (H ++ (B ++ U))).Nodup := by
    rw [flat]
    exact List.nodup_finRange _
  obtain ⟨first, tail⟩ := List.nodup_cons.mp nd
  obtain ⟨_, rest, disH⟩ := List.nodup_append.mp tail
  have disB := (List.nodup_append.mp rest).2.2
  have len : L.tail.length = p + q + p := by
    unfold L
    rw [List.length_tail, List.length_finRange]
    omega
  have value (t) : matching_capacity a p q t =
      if t = o then 2 * a else if t ∈ H then a + 1 else if t ∈ B then a else 1 := rfl
  have later (t) (ht : t ∈ H ++ (B ++ U)) : t ≠ o := fun e => first (e ▸ ht)
  refine ⟨o, H, B, U, two, ap, pq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ordered : o :: (H ++ B ++ U) = L := by simpa only [List.append_assoc] using flat
    rw [ordered]
  · unfold H
    rw [List.length_take, len]
    omega
  · unfold B
    rw [List.length_take, List.length_drop, len]
    omega
  · unfold U
    rw [List.length_drop, List.length_drop, len]
    omega
  · simp [value]
  · intro t ht
    have ne := later t (by simp [ht])
    simp [value, ne, ht]
  · intro t ht
    have ne := later t (by simp [ht])
    have miss : t ∉ H := fun h => disH t h t (List.mem_append.mpr (.inl ht)) rfl
    simp [value, ne, miss, ht]
  · intro t ht
    have ne := later t (by simp [ht])
    have mh : t ∉ H := fun h => disH t h t (List.mem_append.mpr (.inr ht)) rfl
    have mb : t ∉ B := fun h => disB t h t ht rfl
    simp [value, ne, mh, mb]

theorem make_family (a p q : Nat) (two : 2 ≤ a) (ap : a ≤ p) (pq : p ≤ q) :
    ∃ c : Row (1 + p + q + p), ∃ o H B U, Family c a p q o H B U :=
  ⟨matching_capacity a p q, matching_layout a p q two ap pq⟩

variable {m : Nat} {c : Row m} {a p q : Nat} {o : Fin m} {H B U : List (Fin m)}

theorem Family.capacity_sum (fam : Family c a p q o H B U) :
    total c = 2 * a + p * (a + 1) + q * a + p := by
  have high : (H.map c).sum = p * (a + 1) := by
    rw [List.map_congr_left (g := fun _ => a + 1) fam.ch]
    simp [List.map_const', List.sum_replicate_nat, fam.lh]
  have candidates : (B.map c).sum = q * a := by
    rw [List.map_congr_left (g := fun _ => a) fam.cb]
    simp [List.map_const', List.sum_replicate_nat, fam.lb]
  have units : (U.map c).sum = p := by
    rw [List.map_congr_left (g := fun _ => 1) fam.cu]
    simp [List.map_const', List.sum_replicate_nat, fam.lu]
  rw [total, ← (fam.order.map c).sum_nat]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    fam.co, high, candidates, units, Nat.add_assoc]

/-- Both rows have strictly positive totals. -/
theorem Family.nontrivial (fam : Family c a p q o H B U) :
    0 < totalX a ∧ totalX a < total c := by
  have two := fam.two
  have enough := Nat.mul_le_mul_right (a + 1) fam.ap
  rw [fam.capacity_sum]
  unfold totalX
  exact ⟨Nat.mul_pos (by omega) (by omega), by omega⟩

#print axioms matching_layout
#print axioms make_family
#print axioms Family.capacity_sum
#print axioms Family.nontrivial

end Transfers.Match
