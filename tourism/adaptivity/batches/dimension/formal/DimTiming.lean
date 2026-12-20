import DimSlots

/-!
# Timing a single deduction

A unit can be taken from the later of a named column and a specified
position of a reply list. The rule uses only the preceding questions.
-/

namespace Transfers.Dimension

variable {m : Nat} {i j p : Fin m} {A B C D T Q : List (Fin m)} {n : Nat}

/-- The marked question precedes slot n, with slots numbered from zero. -/
def Early (B Q : List (Fin m)) (j : Fin m) (n : Nat) : Prop :=
  ∃ A C, Q = A ++ j :: C ∧ (seen B A).length ≤ n

theorem Early.mem (early : Early B Q j n) : j ∈ Q := by
  obtain ⟨A,C,e,_⟩ := early
  simp [e]

theorem Early.at_mark (nq : Q.Nodup) (e : Q = A ++ j :: C) :
    Early B Q j n ↔ (seen B A).length ≤ n := by
  constructor
  · rintro ⟨D,T,h,short⟩
    rw [same_prefix (e ▸ nq) (e.symm.trans h)]
    exact short
  exact fun le => ⟨A,C,e,le⟩

theorem seen_append : seen B (A ++ C) = seen B A ++ seen B C := by simp [seen]

theorem Early.at_slot (e : Q = A ++ i :: C) (hi : i ∈ B) (miss : j ∉ B)
    (count : (seen B A).length = n) : Early B Q j n ↔ j ∈ A := by
  constructor
  · rintro ⟨P,R,h,short⟩
    rcases List.append_eq_append_iff.mp (e.symm.trans h) with ⟨L,eq,rest⟩ | ⟨L,eq,rest⟩
    · have il : i ∈ L := by
        cases L with
        | nil =>
          have : i = j := (List.cons.inj rest).1
          exact False.elim (miss (this ▸ hi))
        | cons a L => exact List.mem_cons.mpr (.inl (List.cons.inj rest).1)
      have pos := List.length_pos_of_mem (mem_seen.mpr ⟨il,hi⟩)
      rw [eq,seen_append,List.length_append] at short
      omega
    · have jl : j ∈ L := by
        cases L with
        | nil =>
          have : j = i := (List.cons.inj rest).1
          exact False.elim (miss (this ▸ hi))
        | cons a L => exact List.mem_cons.mpr (.inl (List.cons.inj rest).1)
      simp [eq,jl]
  · intro ja
    obtain ⟨P,D,h⟩ := List.mem_iff_append.mp ja
    refine ⟨P,D ++ i :: C,by simp [e,h],?_⟩
    rw [h,seen_append,List.length_append] at count
    omega

theorem Early.late_mem (nq : Q.Nodup)
    (late : ¬ Early B Q j n) (hj : j ∈ Q) (size : B.length = n+1) : B ⊆ Q := by
  obtain ⟨A,C,e⟩ := List.mem_iff_append.mp hj
  have gt := Nat.lt_of_not_ge (fun h => late ((Early.at_mark nq e).mpr h))
  have nd := seen_nd (B := B) (List.nodup_append.mp (e ▸ nq)).1
  have sub : seen B A ⊆ B := fun {_} h => (mem_seen.mp h).2
  have le := nd.length_le_of_subset sub
  intro a ha
  by_cases aa : a ∈ seen B A
  · simp [e,(mem_seen.mp aa).1]
  have extra : a :: seen B A ⊆ B := by
    intro x hx
    rcases List.mem_cons.mp hx with eq | h
    · exact eq ▸ ha
    exact sub h
  have := (List.nodup_cons.mpr ⟨aa,nd⟩).length_le_of_subset extra
  rw [List.length_cons] at this
  omega

/-- The index of an observed position is its number of preceding
questions in the same group, regardless of the order outside. -/
theorem slot_index (nb : B.Nodup) (nq : Q.Nodup)
    (order : inOrder B Q = D ++ p :: T)
    (e : Q = A ++ i :: C) (hi : i ∈ B) :
    (seen B A).length = D.length ↔ i = p := by
  have shape : inOrder B Q = seen B A ++ i :: (seen B C ++ free B Q) := by
    simp [inOrder,seen,e,hi]
  constructor
  · intro len
    have eq := shape.symm.trans order
    rcases List.append_eq_append_iff.mp eq with ⟨L,h,rest⟩ | ⟨L,h,rest⟩
    · have nil : L = [] := by
        rw [h,List.length_append] at len
        exact List.length_eq_zero_iff.mp (by omega)
      rw [nil,List.nil_append] at rest
      exact (List.cons.inj rest).1
    · have nil : L = [] := by
        rw [h,List.length_append] at len
        exact List.length_eq_zero_iff.mp (by omega)
      rw [nil,List.nil_append] at rest
      exact (List.cons.inj rest).1.symm
  intro eq
  subst i
  have nd := (inOrder_perm nb nq).nodup_iff.mpr nb
  exact congrArg List.length (same_prefix (shape ▸ nd) (shape.symm.trans order))

/-- If slot n is observed before j, j pays. Otherwise the slot pays. -/
def debit (B : List (Fin m)) (j : Fin m) (n : Nat) : Rule m := fun A a =>
  if a = j then (if n < (seen B A).length then 1 else 0)
  else if (seen B A).length = n ∧ j ∈ A then 1 else 0

theorem debit_at (nb : B.Nodup) (nq : Q.Nodup) (miss : j ∉ B)
    (order : inOrder B Q = D ++ p :: T) :
    ∃ b, (b = j ∨ b = p) ∧
      (b = p → j ∈ Q) ∧ (b = j → j ∈ Q → D.length < (seen B Q).length) ∧
      ∀ A i C, Q = A ++ i :: C → i ∈ j :: B →
        debit B j D.length A i = if i = b then 1 else 0 := by
  have mem := (inOrder_perm nb nq).subset (show p ∈ inOrder B Q by simp [order])
  have jp : j ≠ p := fun e => miss (e ▸ mem)
  by_cases early : Early B Q j D.length
  · refine ⟨p,.inr rfl,(fun _ => early.mem),fun eq => False.elim (jp eq.symm),?_⟩
    intro A i C e hi
    rcases List.mem_cons.mp hi with eq | ib
    · subst i
      have le := (Early.at_mark nq e).mp early
      simp [debit,jp,Nat.not_lt_of_ge le]
    have ij : i ≠ j := fun eq => miss (eq ▸ ib)
    by_cases h : i = p
    · have ix := (slot_index nb nq order e ib).mpr h
      have ja := (Early.at_slot e ib miss ix).mp early
      simp [debit,ix,ja,h,jp.symm]
    have ne := mt (slot_index nb nq order e ib).mp h
    simp [debit,ij,ne,h]
  · refine ⟨j,.inl rfl,fun eq => False.elim (jp eq),?_,?_⟩
    · intro _ hj
      obtain ⟨A,C,e⟩ := List.mem_iff_append.mp hj
      have gt := Nat.lt_of_not_ge (fun h => early ((Early.at_mark nq e).mpr h))
      rw [e,seen_append,List.length_append]
      omega
    intro A i C e hi
    rcases List.mem_cons.mp hi with eq | ib
    · subst i
      have gt := Nat.lt_of_not_ge (fun h => early ((Early.at_mark nq e).mpr h))
      simp [debit,gt]
    have ij : i ≠ j := fun eq => miss (eq ▸ ib)
    have no : ¬ ((seen B A).length = D.length ∧ j ∈ A) :=
      fun h => early ((Early.at_slot e ib miss h.1).mpr h.2)
    simp [debit,ij,no]

end Transfers.Dimension
