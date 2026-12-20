import GapRows

/-!
# Forced questions on a successful transcript

If the total budget falls short of the fixed prefix, a hidden zero
exists. A hidden value of at least two could give one unit to that
zero, breaking the support bound. A second argument handles the
single unit outside the core in the first pattern.
-/
namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {x : Row m} {i j a : Fin m} {Q : List (Fin m)}

def Forces (s : Board m) (x : Row m) (Q : List (Fin m)) :=
  ∀ y, s.OK y → Agree Q x y → s.Yes y

private theorem support (hx : s.OK x) (yes : s.Yes x) :
    ∃ W : List (Fin m), W.Nodup ∧ W.length = s.n + 1 ∧
      ∀ k, k ∈ W ↔ 0 < x k := by
  obtain ⟨U,j,z⟩ := inside hx yes
  have miss : j ∉ U := fun h => s.tc z.out (z.sub h)
  refine ⟨j :: U,List.nodup_cons.mpr ⟨miss,z.nd⟩,by simp [z.len],?_⟩
  intro k
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | hk
    · exact z.pos
    · have := z.high k hk; omega
  · intro pos
    exact Decidable.byContradiction fun h => (Nat.ne_of_gt pos) (z.off _ h)

theorem required (hx : s.OK x) (yes : s.Yes x) (short : Q.length < s.cost)
    (cert : s.Forces x Q) (big : 2 ≤ x i) : i ∈ Q := by
  apply Decidable.byContradiction
  intro hi
  obtain ⟨W,nd,len,mem⟩ := support hx yes
  obtain ⟨j,_,hole⟩ := untouched (Q := W ++ Q) (List.nodup_finRange m) (by
    rw [List.length_append,len,List.length_finRange]
    have := s.room
    omega)
  rw [List.mem_append,not_or] at hole
  have empty := Nat.eq_zero_of_not_pos fun h => hole.1 ((mem j).mpr h)
  have ij : i ≠ j := by intro eq; rw [eq] at big; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ij (by omega) (by
    rw [empty]; exact (s.cap j).1)
  have good := cert y hy (Batch.transfer_agree tr hi hole.2)
  obtain ⟨V,_,lenV,insideV⟩ := support hy good
  have sub : j :: W ⊆ V := by
    intro k hk
    apply (insideV k).mpr
    rcases List.mem_cons.mp hk with rfl | h
    · rw [tr.gain]; omega
    by_cases ki : k = i
    · rw [ki]; have := tr.loss; omega
    have kj : k ≠ j := fun e => hole.1 (e ▸ h)
    rw [← tr.off k ki kj]
    exact (mem k).mp h
  have := (List.nodup_cons.mpr ⟨hole.1,nd⟩).length_le_of_subset sub
  rw [List.length_cons,len,lenV] at this
  omega

/-- The last outside unit cannot be moved unnoticed into a core column
with space. All first-row mass would then lie in the core. -/
theorem require_core (ha : a ∈ s.A) (hj : j ∈ s.L) (hidden : j ∉ Q)
    (cert : s.Forces (s.rowA a j) Q) (hi : i ∈ s.core) (out : i ∉ s.A) : i ∈ Q := by
  apply Decidable.byContradiction
  intro mi
  have ht := s.in_tail.mpr (.inr hj)
  have ji : j ≠ i := fun e => s.tc ht (e.symm ▸ hi)
  have xi : s.rowA a j i = 0 := by simp [rowA,Ne.symm ji,out]
  have xj : s.rowA a j j = 1 := by simp [rowA,s.cl _ hj]
  have hx := (first_pattern ha ht).1
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ji (by rw [xj]; decide)
    (by rw [xi]; exact (s.cap i).1)
  have good := cert y hy (Batch.transfer_agree tr hidden mi)
  have zero (k) (off : k ∉ s.core) : y k = 0 := by
    by_cases kj : k = j
    · rw [kj]; have := tr.loss; omega
    have ki : k ≠ i := fun e => off (e.symm ▸ hi)
    have ka : k ∉ s.A := fun h => off (s.in_core.mpr (.inr (.inl h)))
    rw [← tr.off k kj ki]
    simp [rowA,kj,ka]
  have eq := Batch.total_supported s.ndC zero
  have := core_bound hy good
  rw [hy.2,R] at eq
  omega

#print axioms required
#print axioms require_core

end Transfers.Gap.Board
