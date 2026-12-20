import BatchSharpData

/-!
# Passing rows of the sharp family

All five units must be carried by two columns. A pair using A and
either B or C cannot leave a large enough pair in the other row.
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

theorem pair_bound (hx : Feasible c 5 x) (ij : i ≠ j) : x i + x j ≤ 5 := by
  have sum := Batch.subtotal_le (by simp [ij] : [i,j].Nodup) x
  rw [hx.2] at sum
  simpa using sum

theorem exhausted (hx : Feasible c 5 x) (ij : i ≠ j) (large : 5 ≤ x i + x j)
    (ki : k ≠ i) (kj : k ≠ j) : x k = 0 := by
  have sum := Batch.subtotal_le (by simp [ij,ki,kj] : [k,i,j].Nodup) x
  rw [hx.2] at sum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sum
  omega

theorem no_three (hx : Feasible c 5 x) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pi : 0 < x i) (pj : 0 < x j) (pk : 0 < x k) : ¬ Above x 4 := by
  rintro ⟨a,b,ab,big⟩
  have cover (t) (pos : 0 < x t) : t = a ∨ t = b := by
    by_cases ta : t = a
    · exact .inl ta
    right
    apply Decidable.byContradiction
    intro tb
    have := exhausted hx ab (by omega) ta tb
    omega
  have := cover i pi
  have := cover j pj
  have := cover k pk
  omega

namespace Family

variable (f : Family c q A B C E G) (hx : Feasible c 5 x)
include f hx

theorem x_bounds : x A ≤ 4 ∧ x B ≤ 3 ∧ x C ≤ 3 ∧ x E ≤ 1 := by
  have a := hx.1 A
  have b := hx.1 B
  have d := hx.1 C
  have e := hx.1 E
  rw [f.ca] at a
  rw [f.cb] at b
  rw [f.cc] at d
  rw [f.ce] at e
  exact ⟨a,b,d,e⟩

theorem pass_pair (hi : high A B C i) (hj : j ∈ G) (xi : x i = 3) (xj : x j = 2) :
    Pass c 4 5 x := by
  have ij := f.ne hi hj
  have zero (k) (hk : high A B C k) (ki : k ≠ i) : x k = 0 :=
    exhausted hx ij (by omega) ki (f.ne hk hj)
  refine ⟨⟨i, j, ij, by omega⟩, ?_⟩
  rcases hi with rfl | rfl | rfl
  · refine ⟨B, C, f.bc, ?_⟩
    simp [other, f.cb, f.cc, zero B (.inr (.inl rfl)) f.ab.symm,
      zero C (.inr (.inr rfl)) f.ac.symm]
  · refine ⟨A, C, f.ac, ?_⟩
    simp [other, f.ca, f.cc, zero A (.inl rfl) f.ab,
      zero C (.inr (.inr rfl)) f.bc.symm]
  · refine ⟨A, B, f.ab, ?_⟩
    simp [other, f.ca, f.cb, zero A (.inl rfl) f.ac,
      zero B (.inr (.inl rfl)) f.bc]

theorem pass_bc (sum : x B + x C = 5) : Pass c 4 5 x := by
  obtain ⟨g, hg⟩ := f.nonempty
  have xa := exhausted hx f.bc (by omega) f.ab f.ac
  have xg := exhausted hx f.bc (by omega) (f.bg hg).symm (f.cg_ne hg).symm
  exact ⟨⟨B, C, f.bc, by omega⟩, A, g, f.ag hg,
    by simp [other, f.ca, f.cg g hg, xa, xg]⟩

theorem pass_a (xa : x A = 4) (xb : x B = 0) (xc : x C = 0) : Pass c 4 5 x := by
  have rem : ∃ j, j ≠ A ∧ 0 < x j := by
    apply Classical.byContradiction
    intro none
    have zero (j) (hj : j ∉ [A]) : x j = 0 :=
      Nat.eq_zero_of_not_pos fun gt => none ⟨j, by simpa using hj, gt⟩
    have eq := Batch.total_supported (by simp : [A].Nodup) zero
    simp [hx.2, xa] at eq
  obtain ⟨j, ja, pos⟩ := rem
  exact ⟨⟨A, j, ja.symm, by omega⟩, B, C, f.bc, by simp [other, f.cb, f.cc, xb, xc]⟩

private theorem no_ab (pass : Above (other c x) 5) : x A + x B ≤ 4 ∧ x A + x C ≤ 4 := by
  obtain ⟨xa,xb,xc,_⟩ := f.x_bounds hx
  constructor
  · apply Nat.le_of_not_gt
    intro over
    apply Batch.capped_one (i := C) (A := 3) (t := 2) (by decide)
      (by decide) (by simp [other, f.cc]) _ pass
    intro k kc
    by_cases ka : k = A
    · rw [ka, other, f.ca]
      omega
    by_cases kb : k = B
    · rw [kb, other, f.cb]
      omega
    exact Nat.le_trans (Nat.sub_le ..) (f.cap_small ka kb kc)
  · apply Nat.le_of_not_gt
    intro over
    apply Batch.capped_one (i := B) (A := 3) (t := 2) (by decide)
      (by decide) (by simp [other, f.cb]) _ pass
    intro k kb
    by_cases ka : k = A
    · rw [ka, other, f.ca]
      omega
    by_cases kc : k = C
    · rw [kc, other, f.cc]
      omega
    exact Nat.le_trans (Nat.sub_le ..) (f.cap_small ka kb kc)

private theorem three_two (ab : x A + x B ≤ 4) (ac : x A + x C ≤ 4)
    (ij : i ≠ j) (xi : x i = 3) (xj : x j = 2) :
    x B + x C = 5 ∨ (x A = 3 ∨ x B = 3 ∨ x C = 3) ∧ ∃ k ∈ G, x k = 2 := by
  have hi : high A B C i := by
    rcases f.member i with hi | rfl | hg
    · exact hi
    · have := f.x_bounds hx
      omega
    · have := hx.1 i
      rw [f.cg i hg] at this
      omega
  rcases f.member j with hj | rfl | hg
  · left
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega
  · have := f.x_bounds hx
    omega
  · right
    refine ⟨?_, j, hg, xj⟩
    rcases hi with rfl | rfl | rfl <;> simp [xi]

theorem classify : vote c 4 5 x = true ↔
    x B + x C = 5 ∨
    ((x A = 3 ∨ x B = 3 ∨ x C = 3) ∧ ∃ k ∈ G, x k = 2) ∨
    (x A = 4 ∧ x B = 0 ∧ x C = 0) := by
  rw [vote_true]
  constructor
  · rintro ⟨⟨i,j,ij,big⟩,otherPass⟩
    obtain ⟨ab,ac⟩ := f.no_ab hx otherPass
    by_cases full : x A = 4
    · exact .inr (.inr ⟨full, by omega, by omega⟩)
    have le (k) : x k ≤ 3 := by
      by_cases ka : k = A
      · rw [ka]
        have := f.x_bounds hx
        omega
      exact Nat.le_trans (hx.1 k) (f.cap_non_a ka)
    have := le i
    have := le j
    have := pair_bound hx ij
    have opt := show x i = 3 ∧ x j = 2 ∨ x j = 3 ∧ x i = 2 by omega
    have decision : x B + x C = 5 ∨
        (x A = 3 ∨ x B = 3 ∨ x C = 3) ∧ ∃ k ∈ G, x k = 2 := by
      rcases opt with ⟨xi,xj⟩ | ⟨xj,xi⟩
      · exact f.three_two hx ab ac ij xi xj
      · exact f.three_two hx ab ac ij.symm xj xi
    exact decision.imp_right Or.inl
  · rintro (sum | ⟨highVal, k, hk, xk⟩ | ⟨xa,xb,xc⟩)
    · exact f.pass_bc hx sum
    · rcases highVal with xa | xb | xc
      · exact f.pass_pair hx (.inl rfl) hk xa xk
      · exact f.pass_pair hx (.inr (.inl rfl)) hk xb xk
      · exact f.pass_pair hx (.inr (.inr rfl)) hk xc xk
    · exact f.pass_a hx xa xb xc

end Family

#print axioms no_three
#print axioms Family.classify

end Transfers.BatchSharp
