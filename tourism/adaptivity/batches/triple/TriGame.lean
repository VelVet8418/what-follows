import TriLists

/-!
# Lower bounds with an external list of previous questions

A history records the distinct questions in Q and a completion r of the
answers. The completion may change on unasked coordinates. A second fixed
list V carries any initial constraints inherited from another play.
-/

namespace Transfers.Triple

variable {m R d n : Nat} {c x y z w r : Row m} {f : Row m → Bool}
  {U V B C P Q : List (Fin m)} {i j : Fin m} {H : List (Fin m) → Row m → Prop}

/-- A fresh query may be answered while preserving every earlier reply. -/
def Extends (H : List (Fin m) → Row m → Prop) : Prop :=
  ∀ {Q r}, Q.Nodup → H Q r → ∀ i, i ∉ Q → ∃ w, H (i :: Q) w ∧ Agree Q r w

def Rival (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (z : Row m) (Q : List (Fin m)) (r : Row m) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    Agree V x z ∧ Agree V y z ∧ Agree Q x r ∧ Agree Q y r

def Hold (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (z : Row m) (Q : List (Fin m)) (r : Row m) (n : Nat) : Prop :=
  ∀ (tree : Tree m) (d : Nat),
    (∀ x, Feasible c R x → Agree V x z → Agree Q x r → Runs tree d f x) → n ≤ d

theorem Hold.rule (step : Extends H) (nd : Q.Nodup) (start : H Q r)
    (flip : ∀ B b, B.Nodup → H B b → B.length < n → Rival c R f V z B b) :
    Hold c R f V z Q r (n - Q.length) := by
  intro tree d good
  induction tree generalizing d Q r with
  | leaf a =>
    by_cases done : n ≤ Q.length
    · omega
    obtain ⟨x,y,hx,hy,ne,xv,yv,xq,yq⟩ := flip Q r nd start (by omega)
    exact False.elim (ne ((good x hx xv xq).1.symm.trans (good y hy yv yq).1))
  | ask i next ih =>
    by_cases done : n ≤ Q.length
    · omega
    obtain ⟨x, _, hx, _, _, xv, _, xq, _⟩ := flip Q r nd start (by omega)
    have := (good x hx xv xq).positive
    by_cases known : i ∈ Q
    · have bound := ih (r i) nd start (d := d - 1) (fun a ha av aq =>
        (good a ha av aq).next (aq i known))
      omega
    obtain ⟨w, hw, same⟩ := step nd start i known
    have bound : n - (i :: Q).length ≤ d - 1 := by
      apply ih (w i) (List.nodup_cons.mpr ⟨known,nd⟩) hw
      intro a ha av aq
      have old : Agree Q a r := fun k hk =>
        (aq k (List.mem_cons_of_mem _ hk)).trans (same k hk).symm
      exact (good a ha av old).next (aq i List.mem_cons_self)
    rw [List.length_cons] at bound
    omega

theorem Hold.one (alt : Rival c R f V z Q r) : Hold c R f V z Q r 1 := by
  intro tree d good
  obtain ⟨x,y,hx,hy,ne,xv,yv,xq,yq⟩ := alt
  cases tree with
  | leaf => exact False.elim (ne ((good x hx xv xq).1.symm.trans (good y hy yv yq).1))
  | ask => exact (good x hx xv xq).positive

/-- It suffices to rule out a certificate on each short extension. -/
theorem Hold.fixed (hx : Feasible c R x) (xv : Agree V x z) (xq : Agree Q x r)
    (flip : ∀ B : List (Fin m), B.length < n →
      ∃ y, Feasible c R y ∧ f x ≠ f y ∧ Agree V x y ∧ Agree Q x y ∧ Agree B x y) :
    Hold c R f V z Q r n := by
  intro tree d good
  have ok := good x hx xv xq
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨y,hy,ne,av,aq,ab⟩ := flip (tree.path x) (Nat.lt_of_le_of_lt ok.2 lt)
  have run := good y hy (av.symm.trans xv) (aq.symm.trans xq)
  have same (t : Tree m) (h : Agree (t.path x) x y) : t.eval x = t.eval y := by
    induction t with
    | leaf => rfl
    | ask i next ih =>
      rw [Tree.path] at h
      rw [Tree.eval, Tree.eval, ← h i List.mem_cons_self]
      exact ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk))
  exact ne (ok.1.symm.trans ((same tree ab).trans run.1))

theorem obstruction (ok : AdaptiveAtMost c R f d) (step : Extends H) (start : H [] r)
    (flip : ∀ Q x, Q.Nodup → H Q x → Q.length ≤ d →
      ∃ y z, Feasible c R y ∧ Feasible c R z ∧ f y ≠ f z ∧ Agree Q y x ∧ Agree Q z x) :
    False := by
  have cost : Hold c R f [] r [] r (d + 1) := by
    apply Hold.rule (n := d + 1) step (.nil) start
    intro Q x nd hist len
    obtain ⟨y,z,hy,hz,nf,ay,az⟩ := flip Q x nd hist (by omega)
    exact ⟨y,z,hy,hz,nf,by simp [Agree],by simp [Agree],ay,az⟩
  obtain ⟨tree, solves, depth⟩ := ok
  exact Nat.lt_irrefl d (cost tree d (fun x hx _ _ => ⟨solves x hx, depth x hx⟩))

#print axioms Hold.rule
#print axioms Hold.fixed
#print axioms obstruction

end Transfers.Triple
