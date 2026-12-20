import BatchSharpTree

/-!
# Tests after the first replies in the sharp family

Ask B and all candidates except J. A nonzero B leaves only C and J
to inspect. On zero, ask A and choose one of C, J and E.
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

variable {J : Fin m}

def Hit (G : List (Fin m)) (x : Row m) : Prop := ∃ k ∈ G, x k = 2

theorem hit_agree (same : Agree G x y) : Hit G x ↔ Hit G y := by
  constructor
  · rintro ⟨k,hk,val⟩
    exact ⟨k, hk, (same k hk).symm.trans val⟩
  · rintro ⟨k,hk,val⟩
    exact ⟨k, hk, (same k hk).trans val⟩

theorem hit_last (same : Agree (G.erase J) x y) (eq : x J = y J) : Hit G x ↔ Hit G y := by
  apply hit_agree
  intro k hk
  by_cases kj : k = J
  · rw [kj, eq]
  exact same k ((List.mem_erase_of_ne kj).mpr hk)

namespace Family

variable (f : Family c q A B C E G) (hx : Feasible c 5 x)
include f hx

theorem nonzero_test (nz : x B ≠ 0) :
    vote c 4 5 x = true ↔ x B + x C = 5 ∨ (x B = 3 ∧ Hit G x) := by
  rw [f.classify hx]
  constructor
  · rintro (bc | ⟨hi,k,hk,xk⟩ | ⟨_,zb,_⟩)
    · exact .inl bc
    · right
      refine ⟨?_, k, hk, xk⟩
      rcases hi with xa | xb | xc
      · exact False.elim (nz (exhausted hx (f.ag hk) (by omega) f.ab.symm (f.bg hk)))
      · exact xb
      · exact False.elim (nz (exhausted hx (f.cg_ne hk) (by omega) f.bc (f.bg hk)))
    · exact False.elim (nz zb)
  · rintro (bc | ⟨xb,hit⟩)
    · exact .inl bc
    · exact .inr (.inl ⟨.inr (.inl xb), hit⟩)

theorem zero_test (zb : x B = 0) :
    vote c 4 5 x = true ↔ (x A = 3 ∧ Hit G x) ∨
      (x A = 4 ∧ x C = 0) ∨ (x A = 0 ∧ x C = 3 ∧ Hit G x) := by
  rw [f.classify hx]
  constructor
  · rintro (bc | ⟨hi,k,hk,xk⟩ | ⟨xa,_,zc⟩)
    · have := f.x_bounds hx
      omega
    · rcases hi with xa | xb | xc
      · exact .inl ⟨xa,k,hk,xk⟩
      · omega
      · have za := exhausted hx (f.cg_ne hk) (by omega) f.ac (f.ag hk)
        exact .inr (.inr ⟨za,xc,k,hk,xk⟩)
    · exact .inr (.inl ⟨xa, zc⟩)
  · rintro (⟨xa,hit⟩ | ⟨xa,zc⟩ | ⟨_,xc,hit⟩)
    · exact .inr (.inl ⟨.inl xa, hit⟩)
    · exact .inr (.inr ⟨xa, zb, zc⟩)
    · exact .inr (.inl ⟨.inr (.inr xc), hit⟩)

theorem empty_test (hj : J ∈ G) (zb : x B = 0)
    (no3 : x A ≠ 3) (no4 : x A ≠ 4) (empty : ∀ i ∈ G.erase J, x i = 0) :
    vote c 4 5 x = true ↔ x A = 0 ∧ x E = 0 := by
  rw [f.zero_test hx zb]
  simp only [no3, no4, false_and, false_or]
  constructor
  · rintro ⟨za, xc, k, hk, xk⟩
    exact ⟨za, exhausted hx (f.cg_ne hk) (by omega) f.ce_ne.symm (f.eg hk)⟩
  · rintro ⟨za, ze⟩
    have sum := f.sum x
    rw [hx.2, Batch.list_mass x hj, List.map_congr_left (g := fun _ => 0) empty] at sum
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero] at sum
    have bound := hx.1 J
    rw [f.cg J hj] at bound
    have := f.x_bounds hx
    exact ⟨za, by omega, J, hj, by omega⟩

theorem occupied_test (zb : x B = 0) (no3 : x A ≠ 3) (no4 : x A ≠ 4)
    (used : ¬ ∀ i ∈ G.erase J, x i = 0) :
    vote c 4 5 x = true ↔ x A = 0 ∧ x C = 3 ∧ Hit (G.erase J) x := by
  rw [f.zero_test hx zb]
  simp only [no3, no4, false_and, false_or]
  constructor
  · rintro ⟨za, xc, k, hk, xk⟩
    have kj : k ≠ J := by
      intro eq
      subst k
      apply used
      intro i hi
      obtain ⟨ne, mem⟩ := f.gd.mem_erase_iff.mp hi
      exact exhausted hx (f.cg_ne hk) (by omega) (f.cg_ne mem).symm ne
    exact ⟨za, xc, k, (List.mem_erase_of_ne kj).mpr hk, xk⟩
  · rintro ⟨za, xc, k, hk, xk⟩
    exact ⟨za, xc, k, List.mem_of_mem_erase hk, xk⟩

end Family

#print axioms Family.nonzero_test
#print axioms Family.zero_test
#print axioms Family.empty_test
#print axioms Family.occupied_test

end Transfers.BatchSharp
