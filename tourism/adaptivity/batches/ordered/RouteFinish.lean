import RouteBoard

/-!
# Completing a partial scan

Only accepting inputs need a bound on their scan and a follow-up list.
The construction prunes any branch without an accepting completion.
It counts repeated queries and allows arbitrary replies in Nat.
-/
namespace Transfers.OrderedGap
variable {m : Nat} {c : Row m} {R b : Nat} {f : Row m → Bool}

/-- Each accepting row gives a last list sufficient on the entire
class of rows consistent with its earlier replies. -/
def Finish (c : Row m) (R : Nat) (f : Row m → Bool) (b : Nat)
    (q : List (Fin m)) (x : Row m) :=
  ∃ u : List (Fin m), q.length + u.length ≤ b ∧
    ∀ y z, Feasible c R y → Feasible c R z → f y = true →
      Agree q x y → Agree (q ++ u) y z → f z = true

private theorem ask_list (u : List (Fin m)) (P : Row m → Prop)
    (works : ∀ y z, P y → P z → Agree u y z → f y = f z) :
    ∃ t : Tree m, ∀ x, P x → t.eval x = f x ∧ t.path x = u := by
  induction u generalizing P with
  | nil =>
    by_cases has : ∃ y, P y
    · obtain ⟨y,hy⟩ := has
      exact ⟨.leaf (f y),fun x hx => ⟨works y x hy hx (by simp [Agree]),rfl⟩⟩
    exact ⟨.leaf false,fun x hx => False.elim (has ⟨x,hx⟩)⟩
  | cons i u ih =>
    have child (a : Nat) :
        ∃ t : Tree m, ∀ x, P x ∧ x i = a → t.eval x = f x ∧ t.path x = u := by
      apply ih (fun x => P x ∧ x i = a)
      intro y z hy hz agree
      apply works y z hy.1 hz.1
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact hy.2.trans hz.2.symm
      exact agree k h
    refine ⟨.ask i (fun a => Classical.choose (child a)),?_⟩
    intro x hx
    obtain ⟨eq,path⟩ := Classical.choose_spec (child (x i)) x ⟨hx,rfl⟩
    exact ⟨eq,congrArg (List.cons i) path⟩

private theorem graft (scan : Tree m) (q : List (Fin m)) (P : Row m → Prop)
    (ok : ∀ x, P x → Feasible c R x)
    (seen : ∀ y z, P y → P z → Agree q y z)
    (size : q.length ≤ b)
    (finish : ∀ x, P x → f x = true → Finish c R f b (q ++ scan.path x) x) :
    ∃ t : Tree m, ∀ x, P x → t.eval x = f x ∧ q.length + (t.path x).length ≤ b := by
  induction scan generalizing q P with
  | leaf answer =>
    by_cases has : ∃ x, P x ∧ f x = true
    · obtain ⟨x,hx,yes⟩ := has
      have leaf := finish x hx yes
      rw [Tree.path,List.append_nil] at leaf
      obtain ⟨u,len,solve⟩ := leaf
      have one (y z) (hy : P y) (hz : P z) (agree : Agree u y z) (good : f y = true) :
          f z = true := by
        refine solve y z (ok y hy) (ok z hz) good (seen x y hx hy) ?_
        intro i hi
        exact (List.mem_append.mp hi).elim (seen y z hy hz i) (agree i)
      have works (y z) (hy : P y) (hz : P z) (eq : Agree u y z) : f y = f z :=
        Bool.eq_iff_iff.mpr ⟨one y z hy hz eq,one z y hz hy (fun i h => (eq i h).symm)⟩
      obtain ⟨t,run⟩ := ask_list u P works
      exact ⟨t,fun y hy => ⟨(run y hy).1,by rw [(run y hy).2]; exact len⟩⟩
    refine ⟨.leaf false,fun x hx => ⟨?_,size⟩⟩
    have no : f x ≠ true := fun yes => has ⟨x,hx,yes⟩
    simp [Tree.eval, Bool.eq_false_iff.mpr no]
  | ask i next ih =>
    by_cases has : ∃ x, P x ∧ f x = true
    · obtain ⟨x,hx,yes⟩ := has
      have bound : (q ++ [i]).length ≤ b := by
        obtain ⟨u,len,_⟩ := finish x hx yes
        rw [Tree.path,List.length_append,List.length_cons] at len
        simp
        omega
      have child (a : Nat) :
          ∃ t : Tree m, ∀ y, P y ∧ y i = a →
            t.eval y = f y ∧ (q ++ [i]).length + (t.path y).length ≤ b := by
        refine ih a (q ++ [i]) (fun y => P y ∧ y i = a)
          (fun y h => ok y h.1) ?_ bound ?_
        · intro y z hy hz k hk
          rcases List.mem_append.mp hk with h | h
          · exact seen y z hy.1 hz.1 k h
          have eq : k = i := by simpa using h
          rw [eq,hy.2,hz.2]
        · intro y hy good
          have last := finish y hy.1 good
          rw [Tree.path,hy.2] at last
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using last
      refine ⟨.ask i (fun a => Classical.choose (child a)),?_⟩
      intro y hy
      obtain ⟨eq,len⟩ := Classical.choose_spec (child (y i)) y ⟨hy,rfl⟩
      refine ⟨eq,?_⟩
      rw [Tree.path,List.length_cons,← Nat.add_assoc,Nat.add_right_comm,
        show q.length + 1 = (q ++ [i]).length by simp]
      exact len
    refine ⟨.leaf false,fun x hx => ⟨?_,size⟩⟩
    have no : f x ≠ true := fun yes => has ⟨x,hx,yes⟩
    simp [Tree.eval, Bool.eq_false_iff.mpr no]

theorem complete_scan (scan : Tree m)
    (finish : ∀ x, Feasible c R x → f x = true → Finish c R f b (scan.path x) x) :
    AdaptiveAtMost c R f b := by
  obtain ⟨t,run⟩ := graft (c := c) (R := R) (f := f) (b := b)
    scan [] (Feasible c R) (fun _ h => h) (by simp [Agree]) (Nat.zero_le _) finish
  exact ⟨t,fun x hx => (run x hx).1,fun x hx => by simpa using (run x hx).2⟩

#print axioms complete_scan

end Transfers.OrderedGap
