import CompactSharp

/-!
# A sharp four-column example for the fixed-list saving

Column numbers start at zero. Ask column 1, then ask column 0 if
the reply was zero. Otherwise the last column suffices.
-/

namespace Transfers

variable {m R F D : Nat} {c : Row m} {f : Row m → Bool}

/-- Knowing the public sum allows the last column to be omitted. -/
theorem prefix_all_but_one {order : List (Fin m)} (perm : order.Perm (List.finRange m)) :
    Sufficient c R f (order.take (m - 1)) := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨_, _, _, _, tr, _⟩
  have len := perm.length_eq.trans List.length_finRange
  have := i.isLt
  obtain ⟨e, tail⟩ := List.length_eq_one_iff.mp
    (show (order.drop (m - 1)).length = 1 by rw [List.length_drop, len]; omega)
  have split := List.take_append_drop (m - 1) order
  rw [tail] at split
  have omitted (k) (miss : k ∉ order.take (m - 1)) : k = e := by
    have hk : k ∈ order.take (m - 1) ++ [e] := by
      rw [split]
      exact perm.mem_iff.mpr (List.mem_finRange k)
    simpa [miss] using hk
  by_cases hi : i ∈ order.take (m - 1)
  · exact .inl hi
  by_cases hj : j ∈ order.take (m - 1)
  · exact .inr hj
  exact False.elim (tr.distinct ((omitted i hi).trans (omitted j hj).symm))

/-- A depth-one tree has a fixed list of the same cost. At any greater
    depth, the known sum gives the upper bound m-1 on the fixed cost. -/
theorem dimension_gap (hf : Minimum c R f F) (ha : AdaptiveMinimum c R f D) :
    F - D ≤ m - 3 := by
  by_cases short : D ≤ 1
  · obtain ⟨Q, works, within⟩ := depth_one ha.1 short
    have := hf.1 _ works
    omega
  have := hf.1 _ (prefix_all_but_one (.refl (List.finRange m)))
  rw [List.length_take] at this
  omega

namespace Compact.Four

def capacities : Row 4 := fun i => if i = 0 then 3 else if i = 3 then 1 else 2

private theorem sum (x : Row 4) (hx : Feasible capacities 2 x) :
    x 0 + (x 1 + (x 2 + (x 3 + 0))) = 2 := hx.2

private theorem first (x : Row 4) (hx : Feasible capacities 2 x) : Above x 0 := by
  have := sum x hx
  by_cases left : 0 < x 0 + x 1
  · exact ⟨0, 1, by decide, by omega⟩
  exact ⟨2, 3, by decide, by omega⟩

theorem classify (x : Row 4) (hx : Feasible capacities 2 x) :
    vote capacities 0 4 x = true ↔ x 0 = 0 ∧ (x 1 = 0 ∨ x 2 = 0) := by
  rw [vote_true, Pass, and_iff_right (first x hx)]
  have c0 : capacities 0 = 3 := rfl
  have c1 : capacities 1 = 2 := rfl
  have c2 : capacities 2 = 2 := rfl
  constructor
  · rintro ⟨i, j, ne, big⟩
    have pairs : ∀ i j : Fin 4, i ≠ j → 4 < capacities i + capacities j →
        (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2)) := by decide
    unfold other at big
    rcases pairs i j ne (by omega) with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> omega
  · rintro ⟨h0, h1 | h2⟩
    · exact ⟨0, 1, by decide, by simp [other, c0, c1, h0, h1]⟩
    · exact ⟨0, 2, by decide, by simp [other, c0, c2, h0, h2]⟩

theorem two : TwoBatchAtMost capacities 2 (vote capacities 0 4) 2 := by
  apply two_batch_iff.mpr
  refine ⟨[1], ?_⟩
  intro x _
  by_cases zero : x 1 = 0
  · refine ⟨[0], Nat.le_refl _, ?_⟩
    intro y z hy hz ay az same
    rw [Bool.eq_iff_iff, classify y hy, classify z hz, ay 1 List.mem_cons_self,
      az 1 List.mem_cons_self, zero, same 0 List.mem_cons_self]
    simp
  · refine ⟨[3], Nat.le_refl _, ?_⟩
    intro y z hy hz ay az same
    rw [Bool.eq_iff_iff, classify y hy, classify z hz]
    have := sum y hy
    have := sum z hz
    have := ay 1 List.mem_cons_self
    have := az 1 List.mem_cons_self
    have := same 3 List.mem_cons_self
    omega

theorem fixed : Minimum capacities 2 (vote capacities 0 4) 3 := by
  have classes : largestClassSize capacities 2 (vote capacities 0 4) = 1 := by decide
  have hf := fixed_list_minimum (R := 2) (f := vote capacities 0 4)
    (c := capacities) (by decide)
  rw [classes] at hf
  exact hf

/-- At x=(0,0,1,1), two failing completions change disjoint pairs. -/
theorem certificates (n : Nat) : CertificatesAtMost capacities 2 (vote capacities 0 4) n ↔
    2 ≤ n := by
  refine ⟨?_, fun enough => certificates_of_adaptive (adaptive_of_two_batch (two.mono enough))⟩
  intro ok
  let x : Row 4 := fun i => if i = 2 ∨ i = 3 then 1 else 0
  let y : Row 4 := fun i => if i = 1 ∨ i = 2 then 1 else 0
  let z : Row 4 := fun i => if i = 0 ∨ i = 3 then 1 else 0
  have hx : Feasible capacities 2 x := ⟨by unfold x; decide, rfl⟩
  have hy : Feasible capacities 2 y := ⟨by unfold y; decide, rfl⟩
  have hz : Feasible capacities 2 z := ⟨by unfold z; decide, rfl⟩
  have a : vote capacities 0 4 x ≠ vote capacities 0 4 y := by unfold x y; decide
  have b : vote capacities 0 4 x ≠ vote capacities 0 4 z := by unfold x z; decide
  obtain ⟨Q, len, cert⟩ := ok x hx
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i, sub⟩ : ∃ i, Q ⊆ [i] := by
    cases Q with
    | nil => exact ⟨0, List.nil_subset _⟩
    | cons i t =>
      rw [List.length_cons] at len
      have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨i, ht ▸ List.Subset.refl _⟩
  have agree : ∀ i, x i = y i ∨ x i = z i := by unfold x y z; decide
  rcases agree i with l | r
  · exact a (cert y hy (fun j hj => (List.mem_singleton.mp (sub hj)).symm ▸ l))
  · exact b (cert z hz (fun j hj => (List.mem_singleton.mp (sub hj)).symm ▸ r))

theorem adaptive : AdaptiveMinimum capacities 2 (vote capacities 0 4) 2 :=
  ⟨adaptive_of_two_batch two,
    fun n ok => (certificates n).mp (certificates_of_adaptive ok)⟩

end Compact.Four

/-- At four columns the same witness realizes all five costs.
    Even an arbitrary order gives the optimal prefix length here. -/
theorem compact_four :
    let c := Compact.Four.capacities
    (List.finRange 4).map c = [3, 2, 2, 1] ∧ (∀ i, 0 < c i) ∧ total c = 8 ∧
    Minimum c 2 (vote c 0 4) 3 ∧ AdaptiveMinimum c 2 (vote c 0 4) 2 ∧
    TwoBatchMinimum c 2 (vote c 0 4) 2 ∧
    (∀ n, CertificatesAtMost c 2 (vote c 0 4) n ↔ 2 ≤ n) ∧
    ∀ order : List (Fin 4), order.Perm (List.finRange 4) →
      PrefixMinimum c 2 (vote c 0 4) order 3 := by
  have ha := Compact.Four.adaptive
  have hf := Compact.Four.fixed
  refine ⟨rfl, by decide, rfl, hf, ha,
    ⟨Compact.Four.two, fun n ok => ha.2 n (adaptive_of_two_batch ok)⟩,
    Compact.Four.certificates, ?_⟩
  intro order perm
  refine ⟨prefix_all_but_one perm, ?_⟩
  intro n works
  have := hf.1 _ works
  rw [List.length_take] at this
  omega

#print axioms prefix_all_but_one
#print axioms dimension_gap
#print axioms Compact.Four.classify
#print axioms Compact.Four.two
#print axioms Compact.Four.fixed
#print axioms Compact.Four.certificates
#print axioms compact_four

end Transfers
