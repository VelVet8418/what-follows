import BatchSharpClassify

/-!
# A first list followed by two single questions

The remaining questions may depend on the answers already received.
A plan of this form uses at most three batches.
-/

namespace Transfers

variable {m : Nat}

/-- The first list is q. A single i suffices for every input giving the
    same replies as x to q. For each resulting branch, one more j
    determines the outcome on the entire branch. -/
def TwoFinalQuestions (c : Row m) (R : Nat) (f : Row m → Bool) (q : List (Fin m)) : Prop :=
  ∀ x, Feasible c R x → ∃ i, ∀ y, Feasible c R y → Agree q y x →
    ∃ j, DecidesOn c R f (i :: q) y j

variable {c : Row m} {R n : Nat} {f : Row m → Bool} {q : List (Fin m)}

private theorem attach_list (q : List (Fin m)) (P : Row m → Prop) (n : Nat)
    (branches : ∀ x, P x → ∃ tree, ∀ y, P y → Agree q y x → Runs tree n f y) :
    ∃ tree, ∀ x, P x → Runs tree (q.length + n) f x := by
  induction q generalizing P with
  | nil =>
    by_cases att : ∃ x, P x
    · obtain ⟨x, hx⟩ := att
      obtain ⟨tree, ok⟩ := branches x hx
      rw [List.length_nil, Nat.zero_add]
      exact ⟨tree, fun y hy => ok y hy (by simp [Agree])⟩
    · exact ⟨.leaf false, fun x hx => False.elim (att ⟨x,hx⟩)⟩
  | cons i q ih =>
    have child (v) : ∃ tree, ∀ x, P x ∧ x i = v → Runs tree (q.length + n) f x := by
      apply ih (fun x => P x ∧ x i = v)
      intro x hx
      obtain ⟨tree, ok⟩ := branches x hx.1
      refine ⟨tree, ?_⟩
      intro y hy same
      apply ok y hy.1
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact hy.2.trans hx.2.symm
      · exact same k h
    refine ⟨.ask i (fun v => Classical.choose (child v)), ?_⟩
    intro x hx
    obtain ⟨eval, path⟩ := Classical.choose_spec (child (x i)) x ⟨hx,rfl⟩
    refine ⟨eval, ?_⟩
    rw [Tree.path, List.length_cons, List.length_cons]
    omega

theorem TwoFinalQuestions.adaptive (ok : TwoFinalQuestions c R f q) :
    AdaptiveAtMost c R f (q.length + 2) := by
  have branches (x) (hx : Feasible c R x) :
      ∃ tree, ∀ y, Feasible c R y → Agree q y x → Runs tree 2 f y := by
    obtain ⟨i, next⟩ := ok x hx
    let P := fun y => Feasible c R y ∧ Agree q y x
    have plan : ∃ tree, ∀ y, P y → Runs tree ([i].length + 1) f y := by
      apply attach_list [i] P 1
      intro y hy
      obtain ⟨j, good⟩ := next y hy.1 hy.2
      let Q := fun z => P z ∧ Agree [i] z y
      have final : ∃ tree, ∀ z, Q z → Runs tree ([j].length + 0) f z := by
        apply attach_list [j] Q 0
        intro z hz
        have first (w) (hw : Q w) : Agree (i :: q) w y := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | h
          · exact hw.2 k List.mem_cons_self
          · exact (hw.1.2.trans hy.2.symm) k h
        exact ⟨.leaf (f z), fun w hw same => ⟨good z w hz.1.1 hw.1.1
          (first z hz) (first w hw) (same j List.mem_cons_self).symm, Nat.le_refl _⟩⟩
      obtain ⟨tree, run⟩ := final
      exact ⟨tree, fun z hz eq => run z ⟨hz,eq⟩⟩
    obtain ⟨tree, run⟩ := plan
    exact ⟨tree, fun y hy eq => run y ⟨hy,eq⟩⟩
  obtain ⟨tree, run⟩ := attach_list q (Feasible c R) 2 branches
  exact ⟨tree, fun x hx => (run x hx).1, fun x hx => (run x hx).2⟩

#print axioms TwoFinalQuestions.adaptive

end Transfers
