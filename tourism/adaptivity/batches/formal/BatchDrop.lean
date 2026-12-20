import BatchLast

/-!
# Transfers out of the two large entries in a final completion
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {k : Fin m}

/-- The witness b,h is necessary for passing the second test. -/
def Necessary (c : Row m) (R : Nat) (v : Int) (b h : Fin m) : Prop :=
  ∀ x, Feasible c R x → Above (other c x) v → x b + x h ≤ K c v b h

/-- All entries except possibly i are bounded by t. -/
theorem capped_one (cap : (↑(A + t) : Int) ≤ u) (order : t ≤ A) (hi : x i ≤ A)
    (small : ∀ k, k ≠ i → x k ≤ t) : ¬ Above x u := by
  rintro ⟨r, q, rq, pass⟩
  by_cases ri : r = i
  · subst r
    have := small q rq.symm
    omega
  have := small r ri
  by_cases qi : q = i
  · subst q
    omega
  have := small q qi
  omega

theorem flip_primary (hx : Feasible c R x) (ij : i ≠ j) (xi : x i = A + 1)
    (cap : (↑(A + t) : Int) = u) (order : t ≤ A) (room : t ≤ c j)
    (low : x j < t) (small : ∀ k, k ≠ i → x k ≤ t) :
    FlipAt c R u v x i j := by
  obtain ⟨y, hy, tr⟩ := move_unit hx ij (by omega) (by omega)
  refine ⟨y, hy, tr, fun pass => capped_one (i := i) (x := y)
    (Int.le_of_eq cap) order (by have := tr.loss; omega) ?_ pass.1⟩
  intro k ki
  by_cases kj : k = j
  · subst k
    have := tr.gain
    omega
  rw [← tr.off k ki kj]
  exact small k ki

theorem flip_secondary (need : Necessary c R v b h)
    (hx : Feasible c R x) (sum : x b + x h = K c v b h)
    (ib : i ≠ b) (ih : i ≠ h) (bh : b ≠ h) (xpos : 0 < x i)
    (mem : j = b ∨ j = h) (room : x j + 1 ≤ c j) :
    FlipAt c R u v x i j := by
  have ij : i ≠ j := by rcases mem with rfl | rfl <;> assumption
  obtain ⟨y, hy, tr⟩ := move_unit hx ij xpos room
  refine ⟨y, hy, tr, ?_⟩
  intro pass
  have := need y hy pass.2
  have := tr.gain
  rcases mem with rfl | rfl
  · have := tr.off h ih.symm bh.symm
    omega
  · have := tr.off b ib.symm bh
    omega

/-- Sending a unit to a hidden witness entry lowers the first peak if
    that entry is small. If already full at t, its pair is at capacity K.
    This allows the split on b,h to be fixed before any questions. -/
theorem flip_witness (need : Necessary c R v b h) (hx : Feasible c R x)
    (ib : i ≠ b) (ih : i ≠ h) (bh : b ≠ h)
    (xi : x i = A + 1) (cap : (↑(A + t) : Int) = u) (order : t ≤ A)
    (small : ∀ k, k ≠ i → x k ≤ t) (kt : K c v b h ≤ t)
    (pair : x b + x h ≤ K c v b h) (mem : j = b ∨ j = h) (room : A + 1 ≤ c j) :
    FlipAt c R u v x i j := by
  have ij : i ≠ j := by rcases mem with rfl | rfl <;> assumption
  by_cases low : x j < t
  · exact flip_primary hx ij xi cap order (by omega) low small
  have eq : x b + x h = K c v b h := by rcases mem with rfl | rfl <;> omega
  have := small j ij.symm
  exact flip_secondary need hx eq ib ih bh (by omega) mem (by omega)

/-- When the pool is exhausted, the other large entry and a witness
    zero are both hidden. Move one unit between them. -/
theorem flip_companion (need : Necessary c R v b h) (hx : Feasible c R x)
    (ik : i ≠ k) (ih : i ≠ h) (kh : k ≠ h) (bh : b ≠ h)
    (xi : x i = A + 1) (xk : x k = t) (xh : x h = 0)
    (cap : (↑(A + t) : Int) = u) (order : t ≤ A) (pos : 1 ≤ t)
    (room : 1 ≤ c h)
    (small : 2 ≤ t → ∀ j, j ≠ i → j ≠ k → x j < t)
    (one : t = 1 → k ≠ b ∧ x b = K c v b h) :
    FlipAt c R u v x k h := by
  by_cases first : t = 1
  · obtain ⟨kb, xb⟩ := one first
    exact flip_secondary need hx (by omega) kb kh bh (by omega) (.inr rfl) (by omega)
  obtain ⟨y, hy, tr⟩ := move_unit hx kh (by omega) (by omega)
  refine ⟨y, hy, tr, fun pass => capped_one (A := A + 1) (t := t - 1)
    (i := i) (x := y) (by omega) (by omega) (by rw [← tr.off i ik ih, xi]; omega) ?_ pass.1⟩
  intro j ji
  by_cases jk : j = k
  · subst j
    have := tr.loss
    omega
  by_cases jh : j = h
  · subst j
    have := tr.gain
    omega
  rw [← tr.off j jk jh]
  have := small (by omega) j ji jk
  omega

#print axioms flip_primary
#print axioms flip_witness
#print axioms flip_companion

end Transfers.Batch
