import TriGame

/-!
# Running a two-endpoint play alongside an independent reply rule

A commitment may depend on all prior external questions. A lower bound
on the remaining tree is required only at that commitment.
-/

namespace Transfers.Triple

variable {m R d n : Nat} {c x y z w r : Row m} {f : Row m → Bool}
  {U V B C P Q : List (Fin m)} {i j : Fin m} {H : List (Fin m) → Row m → Prop}

variable {G : Row m → Row m → Prop} {extra : Nat}

def Finish (c : Row m) (R : Nat) (f : Row m → Bool)
    (V : List (Fin m)) (extra : Nat) (Q : List (Fin m)) (r x y : Row m) : Prop :=
  (∃ a b, Feasible c R a ∧ Feasible c R b ∧ f a ≠ f b ∧
    Agree V a x ∧ Agree V b y ∧ Agree Q a r ∧ Agree Q b r) ∧
  (Q.length < extra → Hold c R f V x Q r (extra - Q.length) ∨
    Hold c R f V y Q r (extra - Q.length))

private def Inside (V U : List (Fin m)) (z x : Row m) : Prop :=
  ∀ k ∈ V, k ∉ U → x k = z k

private theorem charge (tree : Tree m) (step : Extends H)
    (after : ∀ Q r, Q.Nodup → (∀ i ∈ Q, i ∉ V) → H Q r →
      ∀ x y, G x y → Finish c R f V extra Q r x y)
    (p : Plays U z G) (sub : U ⊆ V)
    (nd : Q.Nodup) (out : ∀ i ∈ Q, i ∉ V) (hist : H Q r)
    (good : ∀ x, Feasible c R x → Inside V U z x → Agree Q x r → Runs tree d f x) :
    U.length + extra ≤ d + Q.length + 1 := by
  induction tree generalizing U z Q r d with
  | leaf b =>
    obtain ⟨x,y,ends,off⟩ := p.completions
    obtain ⟨a,b',ha,hb,ne,av,bv,aq,bq⟩ := (after Q r nd out hist x y ends).1
    have ga := good a ha (fun k hk miss => (av k hk).trans (off k miss).1) aq
    have gb := good b' hb (fun k hk miss => (bv k hk).trans (off k miss).2) bq
    exact False.elim (ne (ga.1.symm.trans gb.1))
  | ask i next ih =>
    have pos : 1 ≤ d := by
      obtain ⟨x,y,ends,off⟩ := p.completions
      obtain ⟨a,_,ha,_,_,av,_,aq,_⟩ := (after Q r nd out hist x y ends).1
      exact (good a ha (fun k hk miss => (av k hk).trans (off k miss).1) aq).positive
    by_cases fresh : i ∈ U
    · cases p with
      | @last a b z _ ends =>
        simp only [List.length_cons, List.length_nil]
        by_cases short : Q.length < extra
        · obtain ⟨x,y,goal,off⟩ := ends
          have need := (after Q r nd out hist x y goal).2 short
          have cut (w : Row m) (h : ∀ k, k ≠ a → k ≠ b → w k = z k)
              (more : Hold c R f V w Q r (extra - Q.length)) :
              extra - Q.length ≤ d - 1 := by
            apply more (next (w i))
            intro x hx xv xq
            apply (good x hx ?_ xq).next (xv i (sub fresh))
            intro k hk away
            simp at away
            exact (xv k hk).trans (h k away.1 away.2)
          have : extra - Q.length ≤ d - 1 :=
            need.elim (cut x (fun _ ha hb => (off _ ha hb).1))
              (cut y (fun _ ha hb => (off _ ha hb).2))
          omega
        · omega
      | @step U z _ clean _ answer cont =>
        have inc : U.erase i ⊆ V := fun _ h => sub (List.mem_of_mem_erase h)
        have bound : (U.erase i).length + extra ≤ d - 1 + Q.length + 1 := by
          apply ih (answer i) (cont i fresh) inc nd out hist
          intro x hx xv xq
          have atI : x i = answer i := by
            simpa [answerAt] using xv i (sub fresh) clean.not_mem_erase
          apply (good x hx ?_ xq).next atI
          intro k hk miss
          have ki : k ≠ i := fun e => miss (e ▸ fresh)
          simpa [answerAt, ki] using xv k hk (fun e => miss (List.mem_of_mem_erase e))
        rw [List.length_erase_of_mem fresh] at bound
        omega
    by_cases inside : i ∈ V
    · have := ih (z i) p sub nd out hist (d := d - 1)
        (fun x hx xv xq => (good x hx xv xq).next (xv i inside fresh))
      omega
    by_cases known : i ∈ Q
    · have := ih (r i) p sub nd out hist (d := d - 1)
        (fun x hx xv xq => (good x hx xv xq).next (xq i known))
      omega
    obtain ⟨w,hw,same⟩ := step nd hist i known
    have out' (k) (hk : k ∈ i :: Q) : k ∉ V := by
      rcases List.mem_cons.mp hk with rfl | h
      · exact inside
      · exact out k h
    have bound : U.length + extra ≤ d - 1 + (i :: Q).length + 1 := by
      apply ih (w i) p sub (List.nodup_cons.mpr ⟨known, nd⟩) out' hw
      intro x hx xv xq
      have old : Agree Q x r := fun k hk =>
        (xq k (List.mem_cons_of_mem _ hk)).trans (same k hk).symm
      exact (good x hx xv old).next (xq i List.mem_cons_self)
    rw [List.length_cons] at bound
    omega

theorem play_cost (ok : AdaptiveAtMost c R f d)
    (play : Plays V z G) (step : Extends H) (start : H [] r)
    (after : ∀ Q r, Q.Nodup → (∀ i ∈ Q, i ∉ V) → H Q r →
      ∀ x y, G x y → Finish c R f V extra Q r x y) :
    V.length + extra ≤ d + 1 := by
  obtain ⟨tree, solves, depth⟩ := ok
  exact charge tree step after play (.refl _) (.nil) (by simp) start
    (fun x hx _ _ => ⟨solves x hx, depth x hx⟩)

#print axioms play_cost

end Transfers.Triple
