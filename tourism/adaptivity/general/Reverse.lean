import WitnessN

/-!
# Symmetry of the two query minima

The complementary row has a known total. Replacing every answer by
its column capacity minus that answer preserves the information on a
fixed list as well as the complete path through a decision tree.
-/

namespace Transfers

variable {m : Nat} {c x : Row m} {R S h k F D d : Nat} {u v : Int}
  {Q : List (Fin m)}

private theorem complementary_input (balance : R + S = total c)
    (hx : Feasible c S x) : Feasible c R (other c x) := by
  have feasible := other_feasible hx
  rw [show total c - S = R by omega] at feasible
  exact feasible

private theorem complementary_vote (hx : Feasible c S x) :
    voteN c h k u v (other c x) = voteN c k h v u x := by
  rw [Bool.eq_iff_iff, voteN_true, voteN_true, PassN, PassN, other_other hx]
  exact and_comm

private theorem complementary_list (balance : R + S = total c)
    (works : Sufficient c R (voteN c h k u v) Q) :
    Sufficient c S (voteN c k h v u) Q := by
  intro x y hx hy same
  have he : Agree Q (other c x) (other c y) :=
    fun t ht => congrArg (c t - ·) (same t ht)
  have eq := works _ _ (complementary_input balance hx) (complementary_input balance hy) he
  rw [complementary_vote hx, complementary_vote hy] at eq
  exact eq

private theorem complementary_run (c : Row m) (tree : Tree m) :
    ∃ alt : Tree m, ∀ x, alt.eval x = tree.eval (other c x) ∧
      alt.path x = tree.path (other c x) := by
  induction tree with
  | leaf b => exact ⟨.leaf b, fun _ => ⟨rfl, rfl⟩⟩
  | ask i next ih =>
    refine ⟨.ask i (fun a => Classical.choose (ih (c i - a))), ?_⟩
    intro x
    obtain ⟨out, path⟩ := Classical.choose_spec (ih (other c x i)) x
    exact ⟨out, congrArg (List.cons i) path⟩

private theorem complementary_tree (balance : R + S = total c)
    (ok : AdaptiveAtMost c R (voteN c h k u v) d) :
    AdaptiveAtMost c S (voteN c k h v u) d := by
  obtain ⟨tree, solves, depth⟩ := ok
  obtain ⟨alt, run⟩ := complementary_run c tree
  refine ⟨alt, ?_, ?_⟩
  · intro x hx
    rw [(run x).1, solves _ (complementary_input balance hx), complementary_vote hx]
  · intro x hx
    rw [(run x).2]
    exact depth _ (complementary_input balance hx)

/-- Exchanging the two public totals, peak lengths and caps preserves
both minima, including attainment and the lower bound for every strategy. -/
theorem reverse_minima (bound : R ≤ total c)
    (hf : Minimum c R (voteN c h k u v) F)
    (ha : AdaptiveMinimum c R (voteN c h k u v) D) :
    Minimum c (total c - R) (voteN c k h v u) F ∧
    AdaptiveMinimum c (total c - R) (voteN c k h v u) D := by
  have forward := Nat.add_sub_of_le bound
  have back := Nat.sub_add_cancel bound
  obtain ⟨lower, Q, works, len⟩ := hf
  exact ⟨⟨fun L sufficient => lower L (complementary_list back sufficient),
      Q, complementary_list forward works, len⟩,
    complementary_tree forward ha.1, fun d ok => ha.2 d (complementary_tree back ok)⟩

#print axioms reverse_minima

end Transfers
