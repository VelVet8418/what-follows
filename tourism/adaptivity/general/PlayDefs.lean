import ScheduleTools

/-!
# Reply strategies with two free places

A play specifies a reply for every fresh question until two coordinates
remain. At that point the relation P describes the two possible rows.
The relation can include peak conditions or constraints for a later
combination with a disjoint set of coordinates.
-/

namespace Transfers

variable {m : Nat}

/-- Both witnesses match every fixed answer off u,v. The second one has
    opposite completions even after all of V and fewer than extra other
    coordinates have been observed. -/
def ForkN (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (extra : Nat) (r : Row m) (u v : Fin m) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    (∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k) ∧
    (∀ Q : List (Fin m), Q.length < extra →
      ∃ w, Feasible c R w ∧ f w ≠ f y ∧ Agree V w y ∧ Agree Q w y)

def answerAt (r : Row m) (i : Fin m) (a : Nat) : Row m :=
  fun k => if k = i then a else r k

inductive Plays : List (Fin m) → Row m → (Row m → Row m → Prop) → Prop where
  | last {u v : Fin m} {r : Row m} {P : Row m → Row m → Prop}
      (finish : ∃ x y, P x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k) :
      Plays [u, v] r P
  | step {U : List (Fin m)} {r : Row m} {P : Row m → Row m → Prop}
      (nd : U.Nodup) (ne : U ≠ []) (answer : Fin m → Nat)
      (cont : ∀ i ∈ U, Plays (U.erase i) (answerAt r i (answer i)) P) :
      Plays U r P

/-- Use x outside W, and a on W. -/
def mix (W : List (Fin m)) (x a : Row m) : Row m :=
  fun k => if k ∈ W then a k else x k

variable {U : List (Fin m)} {r : Row m} {P : Row m → Row m → Prop}

/-- A play can be completed from every earlier history as well. -/
theorem Plays.completions (p : Plays U r P) :
    ∃ x y, P x y ∧ ∀ k, k ∉ U → x k = r k ∧ y k = r k := by
  induction p with
  | last finish =>
    obtain ⟨x, y, hp, off⟩ := finish
    refine ⟨x, y, hp, ?_⟩
    intro k hk
    simp at hk
    exact off k hk.1 hk.2
  | @step U r P _ ne _ _ ih =>
    obtain ⟨i, h⟩ : ∃ i, i ∈ U := by
      obtain ⟨i, t, e⟩ := List.exists_cons_of_ne_nil ne
      exact ⟨i, by simp [e]⟩
    obtain ⟨x, y, hp, off⟩ := ih i h
    refine ⟨x, y, hp, ?_⟩
    intro k hk
    have ki : k ≠ i := fun e => hk (e ▸ h)
    simpa [answerAt, ki] using off k (fun e => hk (List.mem_of_mem_erase e))

/-- A local correctness and cost statement, for one particular input. -/
def Runs (t : Tree m) (d : Nat) (f : Row m → Bool) (x : Row m) : Prop :=
  t.eval x = f x ∧ (t.path x).length ≤ d

theorem Runs.next {i : Fin m} {branch : Nat → Tree m} {a d : Nat}
    {f : Row m → Bool} {x : Row m}
    (h : Runs (.ask i branch) d f x) (e : x i = a) :
    Runs (branch a) (d - 1) f x := by
  simp only [Runs, Tree.eval, Tree.path, e, List.length_cons] at h
  exact ⟨h.1, Nat.le_sub_of_add_le h.2⟩

theorem Runs.positive {i : Fin m} {branch : Nat → Tree m} {d : Nat}
    {f : Row m → Bool} {x : Row m}
    (h : Runs (.ask i branch) d f x) : 1 ≤ d := by
  have bound := h.2
  rw [Tree.path, List.length_cons] at bound
  omega

end Transfers
