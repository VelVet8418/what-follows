import GapClass

/-!
# Explicit passing rows

Pattern A fills the n positions of A, except for a possible unit
deficit at a. Pattern B leaves b empty and fills the rest of B.
Both use one outside position j.
-/

namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {a b i j : Fin m}

def rowA (s : Board m) (a j : Fin m) : Row m := fun i =>
  if i = j then s.c j
  else if i ∈ s.A then (if i = a then s.n + 4 - s.c j else s.n + 3)
  else 0

def rowB (s : Board m) (b j : Fin m) : Row m := fun i =>
  if i = j then 2
  else if i = s.g then 3
  else if i ∈ s.B ∧ i ≠ b then s.n + 4
  else 0

theorem atA (hj : j ∈ s.tail) (hi : i ∈ s.A) :
    s.rowA a j i = if i = a then s.n + 4 - s.c j else s.n + 3 := by
  have ij : i ≠ j := fun e => s.ta hj (e ▸ hi)
  simp [rowA,ij,hi]

theorem atB (hj : j ∈ s.O) (hi : i ∈ s.B) (ne : i ≠ b) :
    s.rowB b j i = s.n + 4 := by
  have ij : i ≠ j := fun e => s.tb (s.in_tail.mpr (.inl hj)) (e ▸ hi)
  simp [rowB,ij,s.bg hi,hi,ne]

theorem atGate (hj : j ∈ s.O) : s.rowB b j s.g = 3 := by
  simp [rowB,Ne.symm (s.tg (s.in_tail.mpr (.inl hj)))]

theorem first_pattern (ha : a ∈ s.A) (hj : j ∈ s.tail) :
    s.OK (s.rowA a j) ∧ s.Yes (s.rowA a j) ∧
    (∀ i ∈ s.A, 2 ≤ s.rowA a j i) ∧ s.rowA a j j = s.c j := by
  let x := s.rowA a j
  have tip : x j = s.c j := by simp [x,rowA]
  have span := s.capT hj
  have le (i) : x i ≤ s.c i := by
    by_cases hi : i ∈ s.A
    · unfold x
      rw [atA hj hi,s.ca _ hi]
      split <;> omega
    by_cases ij : i = j
    · rw [ij,tip]
      omega
    simp [x,rowA,hi,ij]
  have off (i) (miss : i ∉ j :: s.A) : x i = 0 := by
    simp only [List.mem_cons,not_or] at miss
    simp [x,rowA,miss.1,miss.2]
  have mass : x j + (s.A.map x).sum = s.R := by
    have same (i) (hi : i ∈ s.A.erase a) : x i = s.c i := by
      have ⟨ne,mem⟩ := s.ndA.mem_erase_iff.mp hi
      unfold x
      rw [atA hj mem, s.ca _ mem, ite_eq_right ne]
    have base := s.massA
    rw [Batch.list_mass _ ha,s.ca _ ha] at base
    have aa : x a = s.n + 4 - s.c j := by simp [x,atA hj ha]
    rw [tip,Batch.list_mass x ha,List.map_congr_left same,aa,R]
    omega
  have ok : s.OK x :=
    ⟨le,(Batch.total_supported (List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩) off).trans mass⟩
  refine ⟨ok,passA ok hj mass,?_,tip⟩
  intro i hi
  rw [atA hj hi]
  split <;> omega

theorem second_pattern (hb : b ∈ s.B) (hj : j ∈ s.O) :
    s.OK (s.rowB b j) ∧ s.Yes (s.rowB b j) := by
  let x := s.rowB b j
  let W := s.B.erase b
  have ht := s.in_tail.mpr (.inl hj)
  have tip : x j = 2 := by simp [x,rowB]
  have gate : x s.g = 3 := atGate hj
  have le (i) : x i ≤ s.c i := by
    by_cases ij : i = j
    · rw [ij,tip,s.co _ hj]
      omega
    by_cases ig : i = s.g
    · rw [ig,gate,s.cg]
      omega
    by_cases good : i ∈ s.B ∧ i ≠ b
    · unfold x
      rw [atB hj good.1 good.2,s.cb _ good.1]
      omega
    simp only [x,rowB,ite_eq_right ij,ite_eq_right ig,ite_eq_right good,Nat.zero_le]
  have off (i) (miss : i ∉ j :: s.g :: W) : x i = 0 := by
    simp only [List.mem_cons,not_or] at miss
    have bad : ¬(i ∈ s.B ∧ i ≠ b) := fun h => miss.2.2 ((List.mem_erase_of_ne h.2).mpr h.1)
    simp only [x,rowB,ite_eq_right miss.1,ite_eq_right miss.2.1,ite_eq_right bad]
  have kw : j ∉ W := fun h => s.tb ht (List.mem_of_mem_erase h)
  have gw : s.g ∉ W := fun h => s.bg (List.mem_of_mem_erase h) rfl
  have nd : (j :: s.g :: W).Nodup :=
    List.nodup_cons.mpr ⟨by simp [s.tg ht,kw],List.nodup_cons.mpr ⟨gw,s.ndB.erase b⟩⟩
  have flat (i) (hi : i ∈ W) : x i = s.n + 4 :=
    atB hj (List.mem_of_mem_erase hi) (s.ndB.mem_erase_iff.mp hi).1
  have mass : total x = s.R := by
    rw [Batch.total_supported nd off,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      tip,gate,mass_const flat]
    have len : W.length = s.n - 1 := (List.length_erase_of_mem hb).trans (by rw [s.lenB])
    rw [len,R]
    have := s.sizes.2
    omega
  have ok : s.OK x := ⟨le,mass⟩
  exact ⟨ok,passB ok gate ⟨b,hb,fun i hi ne => atB hj hi ne⟩ ⟨j,hj,tip⟩⟩

#print axioms first_pattern
#print axioms second_pattern

end Transfers.Gap.Board
