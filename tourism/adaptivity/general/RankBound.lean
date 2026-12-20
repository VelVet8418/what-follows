import JointN
import Prefix
import SinglePlay
import TreeFacts
import WitnessN

/-!
# A uniform bound for possibly different peak lengths

For h,k ≥ 2 and positive capacities, any deterministic depth bound d gives
a sufficient prefix of length at most d + max h k in every nonincreasing
capacity order. The proof allows all integer caps and repeated questions.
-/

namespace Transfers

variable {m : Nat} {c z w : Row m} {R h k d s F D P : Nat} {u v : Int}
variable {i j : Fin m} {E A order : List (Fin m)}

/-- Rule out a missed transfer when the second row already passes. -/
theorem singleN (st : Stage c z R h k d u v E i j A s)
    (hw : Feasible c R w) (tr : Transfer j i z w)
    (old : AboveN (other c z) k v) (new : AboveN (other c w) k v) : False := by
  obtain ⟨Y, Z, prior⟩ := prior_witnesses st hw tr old new
  obtain ⟨G, U, W, parts⟩ := parts_exists st.frame.nd A Y
  by_cases mass : (W.map z).sum ≤ s
  · by_cases nil : G = []
    · subst G
      exact One.empty_case st hw tr prior parts mass
    · have pos : 0 < G.length := by
        have zero : G.length ≠ 0 := fun e => nil (List.length_eq_zero_iff.mp e)
        omega
      exact One.low_case st tr prior parts mass pos
  · exact One.high_case st tr prior parts (by omega)

private theorem no_missed_edge (frame : Frame c h k d E i j)
    (ok : AdaptiveAtMost c R (voteN c h k u v) d)
    (edge : Edge c R (voteN c h k u v) i j) : False := by
  obtain ⟨R', h', k', u', v', z, i', j', A, s, st, cases⟩ := orientN frame ok edge
  rcases cases with ⟨w, hw, tr, old, new⟩ | ⟨H, t, cy⟩
  · exact singleN st hw tr old new
  · exact jointN st cy singleN

/-- Ties at the prefix boundary can be resolved in any order. -/
theorem prefix_sufficient_of_order (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (voteN c h k u v) d) :
    Sufficient c R (voteN c h k u v) (order.take (d + max h k)) := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨E, i, j, frame, edge⟩ := prefix_edge_of_order pos hx hy perm sorted miss
  exact no_missed_edge frame ok edge

/-- A specific fixed list, with no minimum or external ordering as input. -/
theorem largest_sufficient (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (ok : AdaptiveAtMost c R (voteN c h k u v) d) :
    Sufficient c R (voteN c h k u v) (largestColumns c (d + max h k)) := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨E, i, j, frame, edge⟩ := prefix_edge pos hx hy miss
  exact no_missed_edge frame ok edge

theorem rank_gap (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (hf : Minimum c R (voteN c h k u v) F) (ha : AdaptiveMinimum c R (voteN c h k u v) D) :
    D ≤ F ∧ F - D ≤ max h k := by
  have := hf.1 _ (largest_sufficient pos hx hy ha.1)
  have := length_largestColumns c (D + max h k)
  exact ⟨adaptive_le_fixed ha hf, by omega⟩

/-- A minimum number of columns before the sorted prefix already suffices. -/
def PrefixMinimum (c : Row m) (R : Nat) (f : Row m → Bool)
    (order : List (Fin m)) (P : Nat) : Prop :=
  Sufficient c R f (order.take P) ∧
    ∀ n, Sufficient c R f (order.take n) → P ≤ n

private theorem least_prefix {f : Row m → Bool} {n : Nat}
    (works : Sufficient c R f (order.take n)) : ∃ P, PrefixMinimum c R f order P := by
  by_cases smaller : ∃ a, a < n ∧ Sufficient c R f (order.take a)
  · obtain ⟨a, ha, hw⟩ := smaller
    exact least_prefix hw
  · exact ⟨n, works, fun a hw => Nat.le_of_not_gt (fun ha => smaller ⟨a, ha, hw⟩)⟩
termination_by n

/-- Both minima and the prefix minimum are attained. Their inequalities
    hold simultaneously for every allowed order of columns. -/
theorem rank_optima (c : Row m) (R h k : Nat) (u v : Int)
    (pos : ∀ t, 0 < c t) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a)) :
    ∃ D F P, AdaptiveMinimum c R (voteN c h k u v) D ∧
      Minimum c R (voteN c h k u v) F ∧ PrefixMinimum c R (voteN c h k u v) order P ∧
      D ≤ F ∧ F ≤ P ∧ P ≤ D + max h k := by
  obtain ⟨D, ha⟩ := adaptive_minimum_exists c R (voteN c h k u v)
  have hf := fixed_list_minimum (R := R) (f := voteN c h k u v) pos
  have works := prefix_sufficient_of_order pos hx hy perm sorted ha.1
  obtain ⟨P, hp⟩ := least_prefix works
  have fp := hf.1 _ hp.1
  rw [List.length_take] at fp
  exact ⟨D, _, P, ha, hf, hp, adaptive_le_fixed ha hf, by omega, hp.2 _ works⟩

#print axioms singleN
#print axioms prefix_sufficient_of_order
#print axioms largest_sufficient
#print axioms rank_gap
#print axioms rank_optima

end Transfers
