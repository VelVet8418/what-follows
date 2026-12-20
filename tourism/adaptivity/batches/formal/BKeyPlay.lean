import BatchBuild
import PlayDefs

/-!
# Choosing a continuation after earlier external observations

At the last pair of free positions, a strategy may commit to either
completion. Its choice may depend on which external questions have already
been asked. The remaining decision tree must still solve the corresponding
restricted problem. This accounts for the timing of the last two questions.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c r z x y : Row m} {R d extra : Nat} {f : Row m → Bool}
variable {V Q U : List (Fin m)} {G : Row m → Row m → Prop}

/-- Lower bound with the values on Q fixed to z. -/
def Need (c : Row m) (R : Nat) (f : Row m → Bool) (Q : List (Fin m))
    (z : Row m) (n : Nat) : Prop :=
  ∀ (tree : Tree m) (d : Nat),
    (∀ w, Feasible c R w → Agree Q w z → Runs tree d f w) → n ≤ d

private theorem one_step {tree : Tree m} (gx : Runs tree d f x) (gy : Runs tree d f y)
    (ne : f x ≠ f y) : 1 ≤ d := by
  cases tree with
  | leaf => exact False.elim (ne (gx.1.symm.trans gy.1))
  | ask => exact gx.positive

theorem need_one (hx : Feasible c R x) (hy : Feasible c R y) (ne : f x ≠ f y)
    (same : Agree Q x y) : Need c R f Q x 1 := by
  intro tree d good
  exact one_step (good x hx (fun _ _ => rfl)) (good y hy fun k hk => (same k hk).symm) ne

/-- The pair of completions may depend on the next query, since both agree
    at that query and on all of the fixed observations. -/
theorem need_two (i₀ : Fin m)
    (flex : ∀ i, ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
      Agree Q x z ∧ Agree Q y z ∧ x i = y i) : Need c R f Q z 2 := by
  intro tree d good
  cases tree with
  | leaf =>
    obtain ⟨x, y, hx, hy, ne, ax, ay, _⟩ := flex i₀
    exact False.elim (ne ((good x hx ax).1.symm.trans (good y hy ay).1))
  | ask i branch =>
    obtain ⟨x, y, hx, hy, ne, ax, ay, same⟩ := flex i
    have h := one_step ((good x hx ax).next same) ((good y hy ay).next (a := y i) rfl) ne
    omega

def Extension (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (extra : Nat) (x y : Row m) : Prop :=
  Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    ∀ Q : List (Fin m), Q.length < extra →
      ∃ z, (z = x ∨ z = y) ∧ Need c R f (V ++ Q) z (extra - Q.length)

private def Consistent (V U Q : List (Fin m)) (r x : Row m) : Prop :=
  ∀ k, k ∉ U → k ∈ V ∨ k ∈ Q → x k = r k

private theorem charge (tree : Tree m)
    (after : ∀ x y, G x y → Extension c R f V extra x y)
    (p : Plays U r G) (sub : U ⊆ V) (Q : List (Fin m))
    (good : ∀ x, Feasible c R x → Consistent V U Q r x → Runs tree d f x) :
    U.length + extra ≤ d + Q.length + 1 := by
  induction tree generalizing U r d Q with
  | leaf =>
    obtain ⟨x, y, ends, off⟩ := p.completions
    obtain ⟨hx, hy, ne, _⟩ := after x y ends
    have gx := good x hx fun k hk _ => (off k hk).1
    have gy := good y hy fun k hk _ => (off k hk).2
    exact False.elim (ne (gx.1.symm.trans gy.1))
  | ask i branch ih =>
    have positive : 1 ≤ d := by
      obtain ⟨x, y, ends, off⟩ := p.completions
      exact (good x (after x y ends).1 fun k hk _ => (off k hk).1).positive
    by_cases inside : i ∈ U
    · cases p with
      | @last u v r _ finish =>
        simp only [List.length_cons, List.length_nil]
        by_cases short : Q.length < extra
        · obtain ⟨x, y, ends, off⟩ := finish
          obtain ⟨z, hz, need⟩ := (after x y ends).2.2.2 Q short
          have cut : extra - Q.length ≤ d - 1 := by
            apply need (branch (z i))
            intro w hw same
            apply (good w hw ?_).next (same i (List.mem_append.mpr (.inl (sub inside))))
            intro k hk seen
            have eq := same k (List.mem_append.mpr seen)
            simp at hk
            rcases hz with rfl | rfl
            · exact eq.trans (off k hk.1 hk.2).1
            · exact eq.trans (off k hk.1 hk.2).2
          omega
        · omega
      | @step U r _ nd _ answer cont =>
        have next : ∀ x, Feasible c R x →
            Consistent V (U.erase i) Q (answerAt r i (answer i)) x →
            Runs (branch (answer i)) (d - 1) f x := by
          intro x hx h
          have eq : x i = answer i := by
            simpa [answerAt] using h i nd.not_mem_erase (.inl (sub inside))
          apply (good x hx ?_).next eq
          intro k hk hv
          have ki : k ≠ i := fun e => hk (e ▸ inside)
          simpa [answerAt, ki] using h k (fun e => hk (List.mem_of_mem_erase e)) hv
        have sub' : U.erase i ⊆ V := fun _ hk => sub (List.mem_of_mem_erase hk)
        have bound := ih (answer i) (cont i inside) sub' Q next
        rw [List.length_erase_of_mem inside] at bound
        omega
    · have next : ∀ x, Feasible c R x → Consistent V U (i :: Q) r x →
          Runs (branch (r i)) (d - 1) f x := by
        intro x hx h
        apply (good x hx ?_).next (h i inside (.inr List.mem_cons_self))
        intro k hk seen
        exact h k hk (seen.imp_right (List.mem_cons_of_mem i))
      have bound := ih (r i) p sub (i :: Q) next
      rw [List.length_cons] at bound
      omega

theorem play_cost (ok : AdaptiveAtMost c R f d) (play : Plays V z G)
    (after : ∀ x y, G x y → Extension c R f V extra x y) :
    V.length + extra ≤ d + 1 := by
  obtain ⟨tree, solves, depth⟩ := ok
  exact charge tree after play (.refl _) [] (fun x hx _ => ⟨solves x hx, depth x hx⟩)

#print axioms play_cost

end Transfers.Batch.Key
