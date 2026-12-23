import ColumnIndex
namespace Transfers.ColumnIndex
variable {m n R h k D : Nat} {U V : Int} {c x : Row m} {y : Row n}
variable (s : ColumnIndex m n)

theorem simulate (tree : Tree m) :
    ∃ t : Tree n, ∀ y, t.eval y = tree.eval (s.push y) ∧
      (t.path y).length ≤ (tree.path (s.push y)).length := by
  induction tree with
  | leaf b => exact ⟨.leaf b,fun _ => ⟨rfl,Nat.le_refl _⟩⟩
  | ask i next ih =>
    by_cases ok : s.col (s.back i) = i
    · refine ⟨.ask (s.back i) (fun v => Classical.choose (ih v)),?_⟩
      intro y
      obtain ⟨out,path⟩ := Classical.choose_spec (ih (y (s.back i))) y
      have eq : s.push y i = y (s.back i) := by simp [push,ok]
      simp only [Tree.eval,Tree.path,List.length_cons,eq]
      exact ⟨out,Nat.succ_le_succ path⟩
    obtain ⟨t,run⟩ := ih 0
    refine ⟨t,?_⟩
    intro y
    have eq : s.push y i = 0 := by simp [push,ok]
    simp only [Tree.eval,Tree.path,List.length_cons,eq]
    exact ⟨(run y).1,Nat.le.step (run y).2⟩

theorem adaptive (keep : s.Keeps c) (H : h ≤ n) (K : k ≤ n)
    (tree : AdaptiveAtMost c R (voteN c h k U V) D) :
    AdaptiveAtMost (s.pull c) R (voteN (s.pull c) h k U V) D := by
  obtain ⟨u,sol,dep⟩ := tree
  obtain ⟨t,run⟩ := s.simulate u
  refine ⟨t,?_,fun y hy => Nat.le_trans (run y).2 (dep _ (s.feasible_push hy))⟩
  intro y hy
  rw [(run y).1,sol _ (s.feasible_push hy),← s.vote keep (s.feasible_push hy) H K,s.pull_push]

theorem batch (keep : s.Keeps c) (H : h ≤ n) (K : k ≤ n)
    (plan : TwoBatchAtMost (s.pull c) R (voteN (s.pull c) h k U V) D) :
    TwoBatchAtMost c R (voteN c h k U V) D := by
  obtain ⟨Q,first⟩ := two_batch_iff.mp plan
  have agree (Q : List (Fin n)) (x y : Row m) (a : Agree (Q.map s.col) x y) :
      Agree Q (s.pull x) (s.pull y) :=
    fun i hi => a (s.col i) (List.mem_map_of_mem hi)
  apply two_batch_iff.mpr
  refine ⟨Q.map s.col,?_⟩
  intro x hx
  obtain ⟨B,len,ok⟩ := first _ (s.feasible_pull keep hx)
  refine ⟨B.map s.col,by rw [List.length_map,List.length_map]; exact len,?_⟩
  intro y z hy hz ay az read
  rw [← s.vote keep hy H K,← s.vote keep hz H K]
  exact ok _ _ (s.feasible_pull keep hy) (s.feasible_pull keep hz)
    (agree _ _ _ ay) (agree _ _ _ az) (agree _ _ _ read)

theorem reduce (keep : s.Keeps c) (H : h ≤ n) (K : k ≤ n)
    (tree : AdaptiveAtMost c R (voteN c h k U V) D)
    (bound : AdaptiveAtMost (s.pull c) R (voteN (s.pull c) h k U V) D →
      TwoBatchAtMost (s.pull c) R (voteN (s.pull c) h k U V) (D+1)) :
    TwoBatchAtMost c R (voteN c h k U V) (D+1) :=
  s.batch keep H K (bound (s.adaptive keep H K tree))

#print axioms reduce
end Transfers.ColumnIndex
