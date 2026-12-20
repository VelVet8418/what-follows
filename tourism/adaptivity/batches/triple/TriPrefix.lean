import TriChoice
import TriCommon

/-!
# Cutting a sufficient prefix at the rank-three boundary
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R d D F B P : Nat} {u v : Int}
  {order : List (Fin m)}

/-- In the given order, omit one of the first five columns from the
    initial d+2, then query it or the next column. -/
def ThreePeakBoundaryPlan (c : Row m) (R : Nat) (f : Row m → Bool)
    (order : List (Fin m)) (d : Nat) : Prop :=
  ∃ E p L b, order = E ++ p :: L ∧ E.length = d + 2 ∧ L ≠ [] ∧
    b ∈ E.take 5 ∧ BatchChoice c R f E p b

namespace Triple

theorem fixed_prefix (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d) :
    Sufficient c R (voteN c 3 3 u v) (order.take (d + 3)) :=
  prefix_sufficient_of_order pos (by decide) (by decide) perm sorted ok

private theorem cut (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d) (three : 3 ≤ d)
    (miss : ¬ Sufficient c R (voteN c 3 3 u v) (order.take (d + 2))) :
    ∃ p L, order = order.take (d + 2) ++ p :: L ∧
      Setup c R d u v (order.take (d + 2)) p L ∧
      Sufficient c R (voteN c 3 3 u v) (order.take (d + 2) ++ [p]) := by
  have split := List.take_append_drop (d + 2) order
  have nonempty : order.drop (d + 2) ≠ [] := by
    intro nil
    rw [nil, List.append_nil] at split
    apply miss
    rw [split]
    intro x y _ _ eq
    exact congrArg _ (funext fun k => eq k (perm.mem_iff.mpr (List.mem_finRange k)))
  obtain ⟨p, L, suffix⟩ := List.exists_cons_of_ne_nil nonempty
  rw [suffix] at split
  have enough : d + 2 ≤ order.length :=
    Nat.le_of_not_gt (fun lt => nonempty (List.drop_eq_nil_of_le (Nat.le_of_lt lt)))
  have tail : L ≠ [] := by
    intro nil
    rw [nil] at split
    have all (k) : k ∈ order.take (d + 2) ++ [p] :=
      split.symm ▸ perm.mem_iff.mpr (List.mem_finRange k)
    apply miss
    apply sufficient_iff_covers.mpr
    rintro i j ⟨_, _, _, _, tr, _⟩
    by_cases hi : i ∈ order.take (d + 2)
    · exact .inl hi
    by_cases hj : j ∈ order.take (d + 2)
    · exact .inr hj
    have ip : i = p := by simpa [hi] using all i
    have jp : j = p := by simpa [hj] using all j
    exact False.elim (tr.distinct (ip.trans jp.symm))
  have full : (order.take (d + 2) ++ p :: L).Perm (List.finRange m) := by
    rw [split]
    exact perm
  have arranged : (order.take (d + 2) ++ p :: L).Pairwise (fun a b => c b ≤ c a) := by
    rw [split]
    exact sorted
  obtain ⟨head, rest, before⟩ := List.pairwise_append.mp arranged
  have good := fixed_prefix pos perm sorted ok
  rw [show d + 3 = (d + 2) + 1 from rfl, List.take_add, suffix] at good
  exact ⟨p, L, split.symm,
    ⟨ok, pos, List.length_take_of_le enough, three, full, tail,
      fun i hi => before i hi p List.mem_cons_self, (List.pairwise_cons.mp rest).1, head⟩, good⟩

theorem plan_of_missing (pos : ∀ t, 0 < c t)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d) (three : 3 ≤ d)
    (miss : ¬ Sufficient c R (voteN c 3 3 u v) (order.take (d + 2))) :
    ThreePeakBoundaryPlan c R (voteN c 3 3 u v) order d := by
  obtain ⟨p,L,split,s,good⟩ := cut pos perm sorted ok three miss
  obtain ⟨b,hb,choice⟩ := select (fun h => laws h) s good
  exact ⟨_,p,L,b,split,s.len,s.tail,hb,choice⟩

#print axioms fixed_prefix
#print axioms plan_of_missing

end Triple
end Transfers
