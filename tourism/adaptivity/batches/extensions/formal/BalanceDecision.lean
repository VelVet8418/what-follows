import BalanceGuard

/-!
# Concentration subject to solving a decision problem

Suppose the output is still undetermined when every column larger than b
is zero, and the total is at most one above the capacity at b. A list
containing b and the largest d−1 columns is a lower bound on concentration
for all correct depth-d trees. If the decision depends on b alone, this
bound is attained, simultaneously for every number of transcript classes.
-/
namespace Transfers.Balance
variable {m R k n : Nat} {c x y : Row m} {H : List (Fin m)}
  {b : Fin m} {f : Row m → Bool}

def ZeroMixed (c : Row m) (R : Nat) (b : Fin m) (f : Row m → Bool) :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    ∀ i, c b < c i → x i = 0 ∧ y i = 0

private theorem path_decision (T : Tree m) (agree : Agree (T.path x) x y) :
    T.eval x = T.eval y := by
  induction T with
  | leaf _ => rfl
  | ask i next ih =>
    rw [Tree.path] at agree
    rw [Tree.eval,Tree.eval,← agree i List.mem_cons_self]
    exact ih _ (fun j hj => agree j (List.mem_cons_of_mem _ hj))

theorem constrained (T : Tree m) (mass : R ≤ c b + 1)
    (top : Top c [] H) (high : ∀ j ∈ H, c b < c j)
    (mixed : ZeroMixed c R b f)
    (correct : ∀ x, Feasible c R x → T.eval x = f x)
    (bound : T.Within c R (b::H).length)
    (fit : Fits (Feasible c R) (fun _ => b::H) k n) :
    Fits (Feasible c R) T.path k n := by
  obtain ⟨z,w,hz,hw,diff,zero⟩ := mixed
  have force : ∃ j ∈ T.path z, c j ≤ c b := by
    apply Classical.byContradiction
    intro none
    apply diff
    rw [← correct z hz,← correct w hw]
    apply path_decision
    intro j hj
    have big : c b < c j := Nat.lt_of_not_ge (fun le => none ⟨j,hj,le⟩)
    exact (zero j big).1.trans (zero j big).2.symm
  have same : OpenRow c R [] c = Feasible c R := by
    funext x
    simp [OpenRow,Agree]
  have bnd : Within T c R [] c (b::H).length := fun x hx => bound x hx.1
  have ok : OpenRow c R [] c z := by rw [same]; exact hz
  rw [← same] at fit ⊢
  refine fits_of_images T ?_ fit
  intro rows valid
  exact reserved T mass top high (by simp) (fun j h => (zero j h).1) ok force bnd valid

/-- A prescribed list with the correct output and exactly the prescribed path.
The path is identical on all inputs including infeasible ones. -/
theorem read_list (Q : List (Fin m)) (works : Sufficient c R f Q) :
    ∃ T : Tree m, (∀ x, Feasible c R x → T.eval x = f x) ∧ ∀ x, T.path x = Q := by
  suffices ∀ P : Row m → Prop, (∀ x y, P x → P y → Agree Q x y → f x = f y) →
      ∃ T : Tree m, (∀ x, P x → T.eval x = f x) ∧ ∀ x, T.path x = Q from
    this _ works
  clear works
  induction Q with
  | nil =>
    intro P h
    by_cases nonempty : ∃ y, P y
    · obtain ⟨y,hy⟩ := nonempty
      exact ⟨.leaf (f y),fun x hx => h y x hy hx (by simp [Agree]),fun _ => rfl⟩
    exact ⟨.leaf false,fun x hx => False.elim (nonempty ⟨x,hx⟩),fun _ => rfl⟩
  | cons i L ih =>
    intro P h
    have child (v : Nat) := ih (fun x => P x ∧ x i = v) (by
      intro x y hx hy agree
      refine h x y hx.1 hy.1 ?_
      intro j hj
      rcases List.mem_cons.mp hj with rfl|after
      · exact hx.2.trans hy.2.symm
      exact agree j after)
    refine ⟨.ask i (fun v => Classical.choose (child v)),?_,?_⟩
    · intro x hx
      exact (Classical.choose_spec (child (x i))).1 x ⟨hx,rfl⟩
    intro x
    rw [Tree.path,(Classical.choose_spec (child (x i))).2]

theorem optimum (mass : R ≤ c b + 1) (top : Top c [] H)
    (high : ∀ j ∈ H, c b < c j) (mixed : ZeroMixed c R b f)
    (works : Sufficient c R f (b::H)) :
    ∃ A : Tree m, (∀ x, Feasible c R x → A.eval x = f x) ∧ (∀ x, A.path x = b::H) ∧
      ∀ T : Tree m, (∀ x, Feasible c R x → T.eval x = f x) → T.Within c R (b::H).length →
        ∀ k n, Fits (Feasible c R) A.path k n → Fits (Feasible c R) T.path k n := by
  obtain ⟨A,ok,paths⟩ := read_list _ works
  refine ⟨A,ok,paths,?_⟩
  intro T valid depth k n fit
  rw [show A.path = fun _ => b::H from funext paths] at fit
  exact constrained T mass top high mixed valid depth fit

#print axioms constrained
#print axioms optimum
end Transfers.Balance
