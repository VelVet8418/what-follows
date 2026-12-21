import GatesWhole
import GatesSparse

/-!
# Case D and the exact two-list lower bound
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {q : List (Fin m)} {a b g h k l : Fin m}

theorem swapA (ma : a ∉ q) (mk : k ∉ q) (mj : j ∉ q) :
    Agree q (s.rowA a k) (s.rowA a j) := by
  intro i hi
  have ia : i ≠ a := fun e => ma (e ▸ hi)
  have ik : i ≠ k := fun e => mk (e ▸ hi)
  have ij : i ≠ j := fun e => mj (e ▸ hi)
  simp [rowA,trim,ia,ik,ij]

/-- First force A. A seen member witnesses a positive value. If A
was missed entirely, case C guarantees a second hidden tail position. -/
theorem Short.forceA (small : s.Short q)
    (ha : a ∈ s.A) (ma : a ∉ q) (hj : j ∈ s.tail) (mj : j ∉ q)
    (r : s.Branch q Q (s.rowA a j)) : s.A ⊆ Q := by
  have p := goodA ha hj
  have same : Agree q (s.rowA a j) (s.rowA a j) := fun _ _ => rfl
  by_cases seen : ∃ i ∈ s.A, i ∈ q
  · obtain ⟨i,hi,ask⟩ := seen
    exact needA hj (r.seen p same (r.inc ask)
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigA hj hi)))
  have next : ∃ k ∈ s.tail, k ∉ q ∧ k ≠ j := by
    apply Classical.byContradiction
    intro no
    exact small.no_A (fun i hi ask => seen ⟨i,hi,ask⟩) hj
      (fun k hk hole => Decidable.byContradiction fun ne => no ⟨k,hk,hole,ne⟩)
  obtain ⟨k,hk,mk,ne⟩ := next
  have pos : 0 < s.rowA a j j := by rw [tipA ha hj]; exact (s.cap j).1
  exact needA hj (r.pair (i := a) p (goodA ha hk) same (swapA ma mk mj)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigA hj ha)) (bigA hk ha)
    pos (zeroA hj ne.symm))

theorem Short.pivot (small : s.Short q)
    (ha : a ∈ s.A) (ma : a ∉ q) (hj : j ∈ s.tail) (mj : j ∉ q)
    (ip : i ∈ s.side) (ask : i ∈ q) : False := by
  obtain ⟨Q,r⟩ := small _ (goodA ha hj)
  have A := small.forceA ha ma hj mj r
  have O : s.O ⊆ Q := by
    intro k hk
    by_cases seen : k ∈ q
    · exact r.inc seen
    have ht := s.in_tail.mpr (.inl hk)
    have need := r.seen (goodA ha ht) (swapA ma seen mj) (A ha)
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigA ht ha))
    exact need k (by rw [tipA ha ht,s.co _ hk]; decide)
  obtain ⟨l,hl,hole⟩ := r.spare A O ip ask
  have pass := goodA ha (s.in_tail.mpr (.inr hl))
  have cert := r.cert _ pass (swapA ma (fun h => hole (r.inc h)) mj)
  exact r.over A (Board.force_side ha hl hole cert) O

theorem batch_lower {d : Nat} (ok : TwoBatchAtMost s.c s.R s.answer d) : s.price ≤ d := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨q,r⟩ := short_first ok small
  obtain ⟨a,ha,ma⟩ := not_all (show ¬s.A ⊆ q from fun h => r.whole (.inl h))
  obtain ⟨j,hj,mj⟩ := not_all (show ¬s.tail ⊆ q from fun h => r.whole (.inr h))
  by_cases hit : ∃ i ∈ s.side, i ∈ q
  · obtain ⟨i,hi,seen⟩ := hit
    exact r.pivot ha ma hj mj hi seen
  exact r.no_side (fun i hi seen => hit ⟨i,hi,seen⟩) ha ma

#print axioms Short.forceA
#print axioms Short.pivot
#print axioms batch_lower

end Transfers.Gates.Board
