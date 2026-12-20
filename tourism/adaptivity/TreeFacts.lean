import Adaptive

/-!
# Fixed questions and decision trees

These facts hold for any Boolean decision. They include repeated queries,
zero capacities, and the case of no feasible input.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R : Nat} {f : Row m → Bool} {d F : Nat}

/-- With at most one question, the root column suffices. If no table is
feasible, even a tree with an internal root needs no fixed questions. -/
theorem depth_one (h : AdaptiveAtMost c R f d) (hd : d ≤ 1) :
    ∃ q, Sufficient c R f q ∧ q.length ≤ d := by
  obtain ⟨t, solves, depth⟩ := h
  cases t with
  | leaf b =>
    exact ⟨[], fun x y hx hy _ => (solves x hx).symm.trans (solves y hy), Nat.zero_le _⟩
  | ask i next =>
    by_cases existsRow : ∃ z, Feasible c R z
    · obtain ⟨z, hz⟩ := existsRow
      have root := depth z hz
      rw [Tree.path, List.length_cons] at root
      have pos : 1 ≤ d := by omega
      refine ⟨[i], ?_, pos⟩
      intro x y hx hy same
      have eq := same i List.mem_cons_self
      rw [← solves x hx, ← solves y hy, Tree.eval, Tree.eval, ← eq]
      have bound := depth x hx
      rw [Tree.path, List.length_cons] at bound
      cases branch : next (x i) with
      | leaf b => rfl
      | ask j rest =>
        rw [branch, Tree.path, List.length_cons] at bound
        omega
    · exact ⟨[], fun x _ hx => False.elim (existsRow ⟨x, hx⟩), Nat.zero_le _⟩

/-- Build a tree for a list, restricting the allowed inputs along each
branch. At the end every remaining input has the same decision. -/
private theorem tree_for_list (q : List (Fin m)) (P : Row m → Prop)
    (works : ∀ x y, P x → P y → Agree q x y → f x = f y) :
    ∃ t : Tree m, ∀ x, P x → t.eval x = f x ∧ t.path x = q := by
  induction q generalizing P with
  | nil =>
    by_cases nonempty : ∃ x, P x
    · obtain ⟨x, hx⟩ := nonempty
      exact ⟨.leaf (f x), fun y hy => ⟨works x y hx hy (by simp [Agree]), rfl⟩⟩
    · exact ⟨.leaf false, fun x hx => False.elim (nonempty ⟨x, hx⟩)⟩
  | cons i q ih =>
    have child (a : Nat) :
        ∃ t : Tree m, ∀ x, P x ∧ x i = a → t.eval x = f x ∧ t.path x = q := by
      apply ih (fun x => P x ∧ x i = a)
      intro x y hx hy agree
      apply works x y hx.1 hy.1
      intro k hk
      rcases List.mem_cons.mp hk with rfl | mem
      · exact hx.2.trans hy.2.symm
      · exact agree k mem
    refine ⟨.ask i (fun a => Classical.choose (child a)), ?_⟩
    intro x hx
    have run := Classical.choose_spec (child (x i)) x ⟨hx, rfl⟩
    exact ⟨run.1, congrArg (List.cons i) run.2⟩

theorem adaptive_of_sufficient {q : List (Fin m)} (works : Sufficient c R f q) :
    AdaptiveAtMost c R f q.length := by
  obtain ⟨t, run⟩ := tree_for_list q (Feasible c R) works
  exact ⟨t, fun x hx => (run x hx).1,
    fun x hx => Nat.le_of_eq (congrArg List.length (run x hx).2)⟩

private theorem least_depth {d : Nat} (h : AdaptiveAtMost c R f d) :
    ∃ n, AdaptiveMinimum c R f n := by
  by_cases smaller : ∃ k, k < d ∧ AdaptiveAtMost c R f k
  · obtain ⟨k, lt, ok⟩ := smaller
    exact least_depth ok
  exact ⟨d, h, fun k ok => Nat.le_of_not_gt fun lt => smaller ⟨k, lt, ok⟩⟩
termination_by d

/-- Asking all columns gives an attainable depth from which to minimize. -/
theorem adaptive_minimum_exists (c : Row m) (R : Nat) (f : Row m → Bool) :
    ∃ d, AdaptiveMinimum c R f d := by
  have all : Sufficient c R f (List.finRange m) := by
    intro x y _ _ same
    exact congrArg f (funext fun i => same i (List.mem_finRange i))
  exact least_depth (adaptive_of_sufficient all)

theorem adaptive_le_fixed (ha : AdaptiveMinimum c R f d) (hf : Minimum c R f F) : d ≤ F := by
  obtain ⟨q, sufficient, len⟩ := hf.2
  rw [← len]
  exact ha.2 _ (adaptive_of_sufficient sufficient)

#print axioms depth_one
#print axioms adaptive_minimum_exists
#print axioms adaptive_le_fixed

end Transfers
