import BatchBounds

/-!
# Two reserved entries at the end of an ordered list

The special entry and a second place of value zero are assigned last.
If the special entry is hidden, moving one unit away from it can make
the first-row test fail while keeping all the earlier answers.
-/

namespace Transfers.Batch.Common

variable {m : Nat} {c x y z r : Row m} {R d A t : Nat} {u v : Int}
  {E L M D C Q W : List (Fin m)} {p i j a b h : Fin m}

/-- Every pair lies at or below the cap if at most one coordinate can
exceed t, and that coordinate is bounded by A. -/
theorem band (xa : x a ≤ A) (st : t ≤ A) (cap : (↑(A + t) : Int) ≤ u)
    (low : ∀ k, k ≠ a → x k ≤ t) : ¬ Above x u := by
  rintro ⟨i, j, ne, big⟩
  by_cases ia : i = a
  · subst i
    have := low j ne.symm
    omega
  have := low i ia
  by_cases ja : j = a
  · subst j
    omega
  have := low j ja
  omega

/-- The ordinary entries were known, but both the donor and the
zero recipient were unasked. Lowering the donor reduces the peak. -/
theorem give_zero (pos : ∀ k, 0 < c k) (hx : Feasible c R x)
    (yes : vote c u v x = true) (ai : a ≠ i) (xa : 0 < x a)
    (xi : 0 < x i) (cap : (↑(x a + x i) : Int) = u + 1)
    (low : ∀ k, k ≠ a → k ≠ i → x k ≤ min (x a) (x i - 1))
    (xj : x j = 0) (strong : 2 ≤ x i) (mi : i ∉ Q) (mj : j ∉ Q) :
    ∃ y, Feasible c R y ∧ vote c u v x ≠ vote c u v y ∧ Agree Q x y := by
  have ij : i ≠ j := by intro e; rw [e] at xi; omega
  have aj : a ≠ j := by intro e; rw [e] at xa; omega
  obtain ⟨y, hy, tr⟩ := move_unit hx ij xi (by have := pos j; omega)
  have ya := tr.off a ai aj
  have yi := tr.loss
  have no : ¬ Above y u := by
    apply below_pair ai (by omega)
    intro k ki ka
    by_cases kj : k = j
    · rw [kj, tr.gain]
      omega
    rw [← tr.off k ki kj]
    have := low k ka ki
    omega
  exact ⟨y, hy, fun e => no (vote_true.mp (e.symm.trans yes)).1, transfer_agree tr mi mj⟩

/-- A row supported in the given list has the same total as its
restriction to that list. -/
theorem supported_sum (nd : M.Nodup) (off : ∀ k, k ∉ M → x k = 0) :
    total x = (M.map x).sum := by
  rw [total_eq_partial_add nd]
  have out : ∀ k ∈ (List.finRange m).filter (fun k => !decide (k ∈ M)), x k = 0 := by
    intro k hk
    exact off k (by simpa using hk)
  rw [List.map_congr_left (g := fun _ => 0) out]
  simp [List.map_const', List.sum_replicate_nat]

/-- Locate a final pair of values even when either appears earlier. -/
theorem peel {P : List Nat} {a b : Nat} (vals : M.map x = P ++ [a, b]) :
    ∃ (S : List (Fin m)) (i j : Fin m),
      M = S ++ [i, j] ∧ S.map x = P ∧ x i = a ∧ x j = b := by
  induction P generalizing M with
  | nil =>
    cases M with
    | nil => simp at vals
    | cons i M =>
      cases M with
      | nil => simp at vals
      | cons j M =>
        simp only [List.map_cons, List.nil_append, List.cons.injEq, List.map_eq_nil_iff] at vals
        exact ⟨[], i, j, by simp [vals.2.2], rfl, vals.1, vals.2.1⟩
  | cons n P ih =>
    cases M with
    | nil => simp at vals
    | cons i M =>
      rw [List.map_cons, List.cons_append, List.cons.injEq] at vals
      obtain ⟨S, j, k, eq, hd, xj, xk⟩ := ih vals.2
      exact ⟨i :: S, j, k, by rw [eq, List.cons_append], by rw [List.map_cons, vals.1, hd], xj, xk⟩

/-- If at least as many entries as there are reserved positions are
hidden, the entire reserved tail is hidden. -/
theorem hidden {S T : List (Fin m)} (eq : D ++ C = S ++ T)
    (size : T.length ≤ C.length) : T ⊆ C := by
  induction D generalizing S with
  | nil =>
    rw [List.nil_append] at eq
    rw [eq]
    exact fun {_} h => List.mem_append.mpr (.inr h)
  | cons i D ih =>
    cases S with
    | nil =>
      have := congrArg List.length eq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    | cons j S =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at eq
      exact ih eq.2

#print axioms give_zero

end Transfers.Batch.Common
