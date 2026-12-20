import PlayDefs

/-!
# Replies in a prescribed order

In a distinguished set B, the first distinct question takes the first
entry of L and so on. Other questions get the base value. It suffices to
show ambiguity for any short prefix and any list of external questions.
The unasked places may be put in any order after that prefix.
-/

namespace Transfers

variable {m : Nat} {c z r : Row m} {R d n : Nat} {f : Row m → Bool}
variable {A B C Q : List (Fin m)} {L : List Nat}

private theorem realize_order (B : List (Fin m)) (L : List Nat)
    (nd : B.Nodup) (len : B.length = L.length) (z : Row m) :
    ∃ r : Row m, B.map r = L ∧ ∀ k, k ∉ B → r k = z k := by
  induction B generalizing L with
  | nil =>
    have e : L = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨z, e.symm, fun _ _ => rfl⟩
  | cons i B ih =>
    obtain ⟨v, L, rfl⟩ := List.exists_cons_of_ne_nil
      (show L ≠ [] by intro e; simp [e] at len)
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r, vals, off⟩ := ih L tail (by simpa using len)
    refine ⟨answerAt r i v, ?_, ?_⟩
    · have eq : B.map (answerAt r i v) = B.map r := by
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ i := fun e => miss (e ▸ hk)
        simp [answerAt, ne]
      rw [List.map_cons, eq, vals]
      simp [answerAt]
    · intro k hk
      simp at hk
      simp [answerAt, hk.1, off k hk.2]

private theorem prefix_agrees {A C D : List (Fin m)} {x y : Row m}
    (eq : (A ++ C).map x = (A ++ D).map y) : Agree A x y := by
  induction A with
  | nil => simp [Agree]
  | cons i A ih =>
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at eq
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact eq.1
    · exact ih eq.2 k h

private theorem move_first {i : Fin m} (hi : i ∈ C) (loc : (A ++ C).Perm B) :
    ((A ++ [i]) ++ C.erase i).Perm B := by
  rw [List.append_assoc]
  exact ((List.perm_cons_erase hi).symm.append_left A).trans loc

private theorem ordered_bound (tree : Tree m) (nd : B.Nodup) (len : B.length = L.length)
    (finish : ∀ A C Q : List (Fin m), (A ++ C).Perm B →
      (∀ i ∈ Q, i ∉ B) → A.length + Q.length < n →
      ∀ r : Row m, (A ++ C).map r = L → (∀ i, i ∉ B → r i = z i) →
      ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
        Agree (A ++ Q) r x ∧ Agree (A ++ Q) r y)
    (loc : (A ++ C).Perm B) (outside : ∀ i ∈ Q, i ∉ B)
    (vals : (A ++ C).map r = L) (off : ∀ i, i ∉ B → r i = z i)
    (good : ∀ x, Feasible c R x → Agree (A ++ Q) r x → Runs tree d f x) :
    n ≤ d + A.length + Q.length := by
  induction tree generalizing A C Q r d with
  | leaf b =>
    by_cases done : n ≤ A.length + Q.length
    · omega
    obtain ⟨x, y, hx, hy, ne, ax, ay⟩ := finish A C Q loc outside (by omega) r vals off
    exact False.elim (ne ((good x hx ax).1.symm.trans (good y hy ay).1))
  | ask i branch ih =>
    by_cases done : n ≤ A.length + Q.length
    · omega
    obtain ⟨x, _, hx, _, _, ax, _⟩ := finish A C Q loc outside (by omega) r vals off
    have pos := (good x hx ax).positive
    by_cases fresh : i ∈ C
    · have loc' := move_first fresh loc
      obtain ⟨s, values, fixed⟩ := realize_order _ _ (loc'.symm.nodup nd)
        (loc'.length_eq.trans len) z
      have fixed' : ∀ k, k ∉ B → s k = z k :=
        fun k hk => fixed k (fun h => hk (loc'.subset h))
      have same : Agree A r s := by
        apply prefix_agrees (C := C) (D := i :: C.erase i)
        rw [List.append_assoc] at values
        exact vals.trans values.symm
      have advance : ∀ w, Feasible c R w → Agree ((A ++ [i]) ++ Q) s w →
          Runs (branch (s i)) (d - 1) f w := by
        intro w hw he
        apply (good w hw ?_).next (he i (by simp)).symm
        intro k hk
        rcases List.mem_append.mp hk with ha | hq
        · exact (same k ha).trans (he k (by simp [ha]))
        · have notB := outside k hq
          exact (off k notB).trans ((fixed' k notB).symm.trans (he k (by simp [hq])))
      have bound := ih (s i) loc' outside values fixed' advance
      simp only [List.length_append, List.length_cons, List.length_nil] at bound
      omega
    · by_cases inside : i ∈ B
      · have known : i ∈ A := (List.mem_append.mp (loc.mem_iff.mpr inside)).resolve_right fresh
        have advance : ∀ w, Feasible c R w → Agree (A ++ Q) r w →
            Runs (branch (r i)) (d - 1) f w :=
          fun w hw he => (good w hw he).next (he i (by simp [known])).symm
        have bound := ih (r i) loc outside vals off advance
        omega
      · have outside' : ∀ k ∈ i :: Q, k ∉ B := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | h
          · exact inside
          · exact outside k h
        have advance : ∀ w, Feasible c R w → Agree (A ++ i :: Q) r w →
            Runs (branch (r i)) (d - 1) f w := by
          intro w hw he
          apply (good w hw ?_).next (he i (by simp)).symm
          intro k hk
          apply he
          rcases List.mem_append.mp hk with h | h <;> simp [h]
        have bound := ih (r i) loc outside' vals off advance
        rw [List.length_cons] at bound
        omega

/-- A is the ordered list of fresh internal questions, C its remaining
    places and Q the external questions. The hypothesis also covers the
    empty history and the case C is empty. -/
theorem schedule_values (ok : AdaptiveAtMost c R f d) (nd : B.Nodup)
    (len : B.length = L.length)
    (finish : ∀ A C Q : List (Fin m), (A ++ C).Perm B →
      (∀ i ∈ Q, i ∉ B) → A.length + Q.length < n →
      ∀ r : Row m, (A ++ C).map r = L → (∀ i, i ∉ B → r i = z i) →
      ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
        Agree (A ++ Q) r x ∧ Agree (A ++ Q) r y) : n ≤ d := by
  obtain ⟨tree, solves, depth⟩ := ok
  obtain ⟨r, vals, off⟩ := realize_order _ _ nd len z
  exact ordered_bound (A := []) (C := B) (Q := []) tree nd len finish
    (.refl _) (by simp) vals off (fun x hx _ => ⟨solves x hx, depth x hx⟩)

/-- A fixed feasible input cannot have opposite completions on every list
    of length at most the depth budget. -/
theorem static_obstruction {x : Row m} (ok : AdaptiveAtMost c R f d)
    (hx : Feasible c R x)
    (flip : ∀ Q : List (Fin m), Q.length ≤ d →
      ∃ y, Feasible c R y ∧ f x ≠ f y ∧ Agree Q x y) : False := by
  have tooShort : d + 1 ≤ d := by
    apply schedule_values (B := []) (L := []) (z := x) ok (by simp) rfl
    intro A C Q _ _ short r _ off
    have eq : r = x := funext fun i => off i (by simp)
    subst r
    obtain ⟨y, hy, ne, same⟩ := flip (A ++ Q) (by rw [List.length_append]; omega)
    exact ⟨x, y, hx, hy, ne, fun _ _ => rfl, same⟩
  omega

#print axioms schedule_values
#print axioms static_obstruction

end Transfers
