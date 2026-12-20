import TreeFacts

/-!
# Two batches of column queries

The first list is fixed. A function of its answer list selects the
entire second list. Only attainable transcripts contribute to the cost,
and repeated indices count separately.
-/

namespace Transfers

variable {m : Nat}

/-- On a fixed first transcript, the second list separates the decisions. -/
def SecondSufficient (c : Row m) (R : Nat) (f : Row m → Bool)
    (q : List (Fin m)) (answers : List Nat) (s : List (Fin m)) : Prop :=
  ∀ x y, Feasible c R x → Feasible c R y → q.map x = answers → q.map y = answers →
    Agree s x y → f x = f y

def TwoBatchAtMost (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat) : Prop :=
  ∃ (q : List (Fin m)) (second : List Nat → List (Fin m)), ∀ x, Feasible c R x →
    q.length + (second (q.map x)).length ≤ d ∧
    SecondSufficient c R f q (q.map x) (second (q.map x))

def TwoBatchMinimum (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat) : Prop :=
  TwoBatchAtMost c R f d ∧ ∀ n, TwoBatchAtMost c R f n → d ≤ n

variable {c x y : Row m} {R d e F : Nat} {f : Row m → Bool} {q : List (Fin m)}

theorem answers_eq_iff : q.map x = q.map y ↔ Agree q x y := by
  refine ⟨?_, fun same => List.map_congr_left same⟩
  induction q with
  | nil => simp [Agree]
  | cons i q ih =>
    simp only [List.map_cons, List.cons.injEq]
    rintro ⟨hi, tail⟩ k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact hi
    · exact ih tail k h

/-- Each witness s must work for every pair of feasible rows agreeing
    with the given first replies. Hence one s per transcript suffices. -/
theorem two_batch_iff :
    TwoBatchAtMost c R f d ↔
      ∃ q : List (Fin m), ∀ x, Feasible c R x →
        ∃ s : List (Fin m), q.length + s.length ≤ d ∧
          ∀ y z, Feasible c R y → Feasible c R z →
            Agree q y x → Agree q z x → Agree s y z → f y = f z := by
  constructor
  · rintro ⟨q, second, ok⟩
    refine ⟨q, fun x hx => ⟨second (q.map x), (ok x hx).1, ?_⟩⟩
    intro y z hy hz ay az
    exact (ok x hx).2 _ _ hy hz (answers_eq_iff.mpr ay) (answers_eq_iff.mpr az)
  · rintro ⟨q, ok⟩
    have select (a : List Nat) : ∃ s : List (Fin m), (∃ x, Feasible c R x ∧ q.map x = a) →
        q.length + s.length ≤ d ∧ SecondSufficient c R f q a s := by
      by_cases att : ∃ x, Feasible c R x ∧ q.map x = a
      · obtain ⟨x, hx, rfl⟩ := att
        obtain ⟨s, length, good⟩ := ok x hx
        refine ⟨s, fun _ => ⟨length, ?_⟩⟩
        intro y z hy hz ay az
        exact good y z hy hz (answers_eq_iff.mp ay) (answers_eq_iff.mp az)
      · exact ⟨[], fun h => False.elim (att h)⟩
    exact ⟨q, fun a => Classical.choose (select a), fun x hx =>
      Classical.choose_spec (select (q.map x)) ⟨x, hx, rfl⟩⟩

theorem two_batch_of_sufficient (works : Sufficient c R f q) :
    TwoBatchAtMost c R f q.length := by
  apply two_batch_iff.mpr
  refine ⟨q, fun _ _ => ⟨[], Nat.le_refl _, ?_⟩⟩
  intro y z hy hz ay az _
  exact works _ _ hy hz (fun k hk => (ay k hk).trans (az k hk).symm)

theorem TwoBatchAtMost.mono (ok : TwoBatchAtMost c R f d) (le : d ≤ e) :
    TwoBatchAtMost c R f e := by
  obtain ⟨q, second, cert⟩ := ok
  exact ⟨q, second, fun x hx => ⟨Nat.le_trans (cert x hx).1 le, (cert x hx).2⟩⟩

/-- Read one list and then run the continuation chosen by its replies. -/
private def readList (q : List (Fin m)) (next : List Nat → Tree m) : Tree m :=
  match q with
  | [] => next []
  | i :: tail => .ask i (fun a => readList tail (fun r => next (a :: r)))

private theorem readList_run (q : List (Fin m)) (next : List Nat → Tree m) (x : Row m) :
    (readList q next).eval x = (next (q.map x)).eval x ∧
      (readList q next).path x = q ++ (next (q.map x)).path x := by
  induction q generalizing next with
  | nil => exact ⟨rfl, rfl⟩
  | cons i q ih =>
    obtain ⟨out, path⟩ := ih (fun r => next (x i :: r))
    exact ⟨out, congrArg (List.cons i) path⟩

theorem adaptive_of_two_batch (ok : TwoBatchAtMost c R f d) :
    AdaptiveAtMost c R f d := by
  obtain ⟨q, second, cert⟩ := ok
  have output (a b : List Nat) :
      ∃ val : Bool, ∀ x, Feasible c R x → q.map x = a → (second a).map x = b → val = f x := by
    by_cases att : ∃ y, Feasible c R y ∧ q.map y = a ∧ (second a).map y = b
    · obtain ⟨y, hy, rfl, rfl⟩ := att
      refine ⟨f y, ?_⟩
      intro x hx eq eq'
      exact (cert y hy).2 y x hy hx rfl eq (answers_eq_iff.mp eq'.symm)
    · exact ⟨false, fun x hx e e' => False.elim (att ⟨x, hx, e, e'⟩)⟩
  let done (a b : List Nat) : Tree m := .leaf (Classical.choose (output a b))
  let branch (a : List Nat) := readList (second a) (done a)
  refine ⟨readList q branch, ?_, ?_⟩
  · intro x hx
    rw [(readList_run q branch x).1, (readList_run _ _ _).1]
    exact Classical.choose_spec (output _ _) x hx rfl rfl
  · intro x hx
    rw [(readList_run q branch x).2, (readList_run _ _ _).2]
    simpa only [List.length_append, done, Tree.path, List.length_nil, Nat.add_zero]
      using (cert x hx).1

/-- A depth bound of two allows just the root and one question in its branch. -/
theorem depth_two (ok : AdaptiveAtMost c R f d) (short : d ≤ 2) :
    TwoBatchAtMost c R f d := by
  obtain ⟨tree, solves, within⟩ := ok
  apply two_batch_iff.mpr
  cases tree with
  | leaf val =>
    exact ⟨[], fun _ _ => ⟨[], Nat.zero_le _, fun y z hy hz _ _ _ =>
      (solves y hy).symm.trans (solves z hz)⟩⟩
  | ask i next =>
    refine ⟨[i], ?_⟩
    intro x hx
    have len := within x hx
    rw [Tree.path, List.length_cons] at len
    have run (y) (hy : Feasible c R y) (same : Agree [i] y x) :
        (next (x i)).eval y = f y := by
      have := solves y hy
      rw [Tree.eval, same i List.mem_cons_self] at this
      exact this
    cases eq : next (x i) with
    | leaf val =>
      refine ⟨[], show 1 ≤ d by omega, ?_⟩
      intro y z hy hz ay az _
      have ry := run y hy ay
      have rz := run z hz az
      rw [eq] at ry rz
      exact ry.symm.trans rz
    | ask j child =>
      rw [eq, Tree.path, List.length_cons] at len
      refine ⟨[j], show 2 ≤ d by omega, ?_⟩
      intro y z hy hz ay az pair
      have ry := run y hy ay
      have rz := run z hz az
      have ly := within y hy
      rw [Tree.path, List.length_cons, ay i List.mem_cons_self,
        eq, Tree.path, List.length_cons] at ly
      rw [eq, Tree.eval] at ry rz
      rw [← pair j List.mem_cons_self] at rz
      cases ch : child (y j) with
      | leaf val =>
        rw [ch] at ry rz
        exact ry.symm.trans rz
      | ask k child' =>
        rw [ch, Tree.path, List.length_cons] at ly
        omega

private theorem least_two_batch {d : Nat} (ok : TwoBatchAtMost c R f d) :
    ∃ n, TwoBatchMinimum c R f n := by
  by_cases smaller : ∃ k, k < d ∧ TwoBatchAtMost c R f k
  · obtain ⟨k, lt, hk⟩ := smaller
    exact least_two_batch hk
  exact ⟨d, ok, fun k hk => Nat.le_of_not_gt fun lt => smaller ⟨k, lt, hk⟩⟩
termination_by d

theorem two_batch_minimum_exists (c : Row m) (R : Nat) (f : Row m → Bool) :
    ∃ d, TwoBatchMinimum c R f d := by
  have full : Sufficient c R f (List.finRange m) := by
    intro x y _ _ same
    exact congrArg f (funext fun i => same i (List.mem_finRange i))
  exact least_two_batch (two_batch_of_sufficient full)

theorem two_batch_between (ha : AdaptiveMinimum c R f d) (hb : TwoBatchMinimum c R f e)
    (hf : Minimum c R f F) : d ≤ e ∧ e ≤ F := by
  obtain ⟨q, sufficient, len⟩ := hf.2
  rw [← len]
  exact ⟨ha.2 _ (adaptive_of_two_batch hb.1), hb.2 _ (two_batch_of_sufficient sufficient)⟩

#print axioms two_batch_iff
#print axioms adaptive_of_two_batch
#print axioms depth_two
#print axioms two_batch_minimum_exists
#print axioms two_batch_between

end Transfers
