import GatesRows

/-!
# The boundary where all r hidden entries could be positive
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {a u v : Fin m}

theorem room (s : Board m) : s.price + s.n ≤ m := by
  have := s.size
  unfold price
  unfold cost at this
  omega

/-- A large entry and a zero cannot both be unqueried. -/
theorem Good.clash (good : s.Good x) (cert : s.Forces x Q)
    (big : 2 ≤ x i) (zero : x j = 0) (hi : i ∉ Q) (hj : j ∉ Q) : False := by
  have ij : i ≠ j := by intro eq; rw [eq] at big; omega
  obtain ⟨z,hz,tr⟩ := Batch.move_unit good.ok ij (by omega) (by
    rw [zero]; exact (s.cap j).1)
  have pass := cert z hz (Batch.transfer_agree tr hi hj)
  obtain ⟨W,w⟩ := witness good.ok good.yes
  obtain ⟨V,t⟩ := witness hz pass
  have hole : j ∉ W := fun h => (Nat.ne_of_gt ((w.mem j).mp h)) zero
  have sub : j :: W ⊆ V := by
    intro k hk
    apply (t.mem k).mpr
    rcases List.mem_cons.mp hk with rfl | h
    · rw [tr.gain]; omega
    by_cases ki : k = i
    · rw [ki]; have := tr.loss; omega
    have kj : k ≠ j := fun e => hole (e ▸ h)
    rw [← tr.off k ki kj]
    exact (w.mem k).mp h
  have := (List.nodup_cons.mpr ⟨hole,w.nd⟩).length_le_of_subset sub
  rw [List.length_cons,w.len,t.len] at this
  omega

theorem Good.hidden (good : s.Good x) (cert : s.Forces x Q)
    (short : Q.length < s.price) (big : 2 ≤ x i) (hi : i ∉ Q)
    (pos : 0 < x j) : j ∉ Q := by
  intro seen
  obtain ⟨W,w⟩ := witness good.ok good.yes
  have hj := (w.mem j).mpr pos
  obtain ⟨k,_,hole⟩ := untouched (Q := W.erase j ++ Q) (List.nodup_finRange m) (by
    rw [List.length_append,List.length_erase_of_mem hj,w.len,List.length_finRange]
    have := s.room
    omega)
  rw [List.mem_append,not_or] at hole
  have ne : k ≠ j := fun e => hole.2 (e.symm ▸ seen)
  have off := w.off (i := k) (fun h => hole.1 ((List.mem_erase_of_ne ne).mpr h))
  exact good.clash cert big off hi hole.2

theorem Good.seen (good : s.Good x) (cert : s.Forces x Q)
    (short : Q.length < s.price) (pos : 0 < x j) (hj : j ∈ Q)
    (big : 2 ≤ x i) : i ∈ Q := by
  apply Decidable.byContradiction
  exact fun hi => good.hidden cert short big hi pos hj

/-- A second passing row has a large value at u and a zero at v.
The first has positive values at both. They share a final list. -/
theorem Good.partner (good : s.Good x) (cert : s.Forces x Q)
    (short : Q.length < s.price) (other : s.Good y) (both : s.Forces y Q)
    (xu : 0 < x u) (yu : 2 ≤ y u) (xv : 0 < x v) (yv : y v = 0)
    (big : 2 ≤ x i) : i ∈ Q := by
  apply Decidable.byContradiction
  intro miss
  exact other.clash both yu yv (good.hidden cert short big miss xu)
    (good.hidden cert short big miss xv)

/-- A depth strictly below the sequential target leaves more than r
hidden columns, so even this single row forces each large entry. -/
theorem Good.shallow (good : s.Good x) (cert : s.Forces x Q)
    (short : Q.length < s.depth) (big : 2 ≤ x i) : i ∈ Q := by
  apply Decidable.byContradiction
  intro hi
  obtain ⟨W,w⟩ := witness good.ok good.yes
  obtain ⟨j,_,hole⟩ := untouched (Q := W ++ Q) (List.nodup_finRange m) (by
    rw [List.length_append,w.len,List.length_finRange]
    have room := s.size
    unfold cost at room
    have := s.lenL
    omega)
  rw [List.mem_append,not_or] at hole
  exact good.clash cert big (w.off hole.1) hi hole.2

/-- Moving the only outside unit to a side column would leave one
unit in a position of capacity at least three. -/
theorem force_side (ha : a ∈ s.A) (hj : j ∈ s.L) (hidden : j ∉ Q)
    (cert : s.Forces (s.rowA a j) Q) : s.side ⊆ Q := by
  intro i hi
  apply Decidable.byContradiction
  intro mi
  have ht := s.in_tail.mpr (.inr hj)
  have ji : j ≠ i := fun e => s.tp ht (e.symm ▸ hi)
  have ia : i ∉ s.A := fun h => s.ap h hi
  have xi : s.rowA a j i = 0 := by simp [rowA,trim,Ne.symm ji,ia]
  have xj : s.rowA a j j = 1 := by simp [rowA,trim,s.cl _ hj]
  have hx := (goodA ha ht).ok
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ji (by rw [xj]; decide)
    (by rw [xi]; exact (s.cap i).1)
  have yes := cert y hy (Batch.transfer_agree tr hidden mi)
  obtain ⟨W,w⟩ := witness hy yes
  have gain := tr.gain
  have := w.near hy ((w.mem i).mpr (by omega))
  have := s.capC (s.split.mpr (.inl hi))
  omega

#print axioms Good.clash
#print axioms Good.hidden
#print axioms Good.partner
#print axioms Good.shallow
#print axioms force_side

end Transfers.Gates.Board
