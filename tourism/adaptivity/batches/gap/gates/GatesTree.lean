import GatesRoute

/-!
# Realize the sequential schedule as a tree in the shared model
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {b : Fin m}

private def readQueries (q : List (Fin m)) (next : List Nat → Tree m) : Tree m :=
  match q with
  | [] => next []
  | i :: tail => .ask i (fun a => readQueries tail (fun r => next (a :: r)))

private theorem run (q : List (Fin m)) (next : List Nat → Tree m) (x : Row m) :
    (readQueries q next).eval x = (next (q.map x)).eval x ∧
    (readQueries q next).path x = q ++ (next (q.map x)).path x := by
  induction q generalizing next with
  | nil => exact ⟨rfl,rfl⟩
  | cons i q ih =>
    obtain ⟨out,path⟩ := ih (fun r => next (x i :: r))
    exact ⟨out,congrArg (List.cons i) path⟩

/-- Accept if there is a passing completion of all replies. -/
def possible (s : Board m) (b : Fin m) (k : Nat) (a z : List Nat) :=
  ∃ y, s.OK y ∧ s.Yes y ∧ y b = k ∧
    (s.first b k).map y = a ∧ (s.last b k a).map y = z

noncomputable def plan (s : Board m) (b : Fin m) : Tree m := by
  classical
  exact .ask b (fun k =>
    readQueries (s.first b k) (fun a =>
      readQueries (s.last b k a) (fun z => .leaf (decide (s.possible b k a z)))))

theorem possible_iff (hb : b ∈ s.B) (hx : s.OK x) :
    s.possible b (x b) ((s.first b (x b)).map x)
      ((s.last b (x b) ((s.first b (x b)).map x)).map x) ↔ s.Yes x := by
  refine ⟨?_,fun yes => ⟨x,hx,yes,rfl,rfl,rfl⟩⟩
  rintro ⟨y,hy,yes,root,one,two⟩
  apply force_route hb hy yes x hx
  unfold route
  rw [root,one]
  intro i hi
  rcases List.mem_cons.mp hi with rfl | mem
  · exact root
  rcases List.mem_append.mp mem with h | h
  · exact answers_eq_iff.mp one i h
  exact answers_eq_iff.mp two i h

theorem plan_correct (hb : b ∈ s.B) (hx : s.OK x) :
    (s.plan b).eval x = s.answer x ∧ ((s.plan b).path x).length ≤ s.depth := by
  classical
  rw [Bool.eq_iff_iff]
  unfold plan
  simp only [Tree.eval,Tree.path,(run _ _ _).1,(run _ _ _).2,
    List.append_nil,decide_eq_true_eq]
  exact ⟨possible_iff hb hx,length_route hb x⟩

theorem tree_upper (s : Board m) : AdaptiveAtMost s.c s.R s.answer s.depth := by
  obtain ⟨b,hb⟩ := s.someB
  exact ⟨s.plan b,fun _ hx => (plan_correct hb hx).1,fun _ hx => (plan_correct hb hx).2⟩

#print axioms possible_iff
#print axioms plan_correct
#print axioms tree_upper

end Transfers.Gates.Board
