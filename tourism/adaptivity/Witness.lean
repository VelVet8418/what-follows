import Peaks

/-!
# Orienting a missed transfer

Starting with a decision tree and an insufficient list of high-capacity
columns, extract a pair crossing its cap and a witnessing pair for the
other row. Exchanging the rows preserves the entire query path, including
repeated questions.
-/

namespace Transfers

variable {m : Nat} {c x z w : Row m} {R d : Nat} {u v : Int}
variable {i j a : Fin m} {E : List (Fin m)}

private theorem other_sum (hx : Feasible c R x) :
    R + total (other c x) = total c := by
  rw [← hx.2]
  unfold total
  induction List.finRange m with
  | nil => simp
  | cons k l ih =>
    have cell : x k + other c x k = c k := Nat.add_sub_of_le (hx.1 k)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem other_feasible (hx : Feasible c R x) :
    Feasible c (total c - R) (other c x) := by
  have := other_sum hx
  exact ⟨fun _ => Nat.sub_le _ _, by omega⟩

private theorem other_other (hx : Feasible c R x) : other c (other c x) = x := by
  funext k
  have := hx.1 k
  unfold other
  omega

/-- A query to the complementary row can be answered by subtracting the
reported value from its public column capacity. -/
private def exchange (c : Row m) : Tree m → Tree m
  | .leaf b => .leaf b
  | .ask k next => .ask k fun r => exchange c (next (c k - r))

private theorem exchange_run (c x : Row m) (t : Tree m) :
    (exchange c t).eval x = t.eval (other c x) ∧
    (exchange c t).path x = t.path (other c x) := by
  induction t with
  | leaf b => exact ⟨rfl, rfl⟩
  | ask k next ih =>
    simp only [exchange, Tree.eval, Tree.path, List.cons.injEq, true_and]
    exact ih (c k - x k)

private theorem exchange_tree (hz : Feasible c R z)
    (ok : AdaptiveAtMost c R (vote c u v) d) :
    AdaptiveAtMost c (total c - R) (vote c v u) d := by
  have back (x) (hx : Feasible c (total c - R) x) : Feasible c R (other c x) := by
    have := other_sum hz
    have := other_sum hx
    exact ⟨fun _ => Nat.sub_le _ _, by omega⟩
  obtain ⟨t, solves, within⟩ := ok
  refine ⟨exchange c t, ?_, ?_⟩
  · intro x hx
    rw [(exchange_run c x t).1, solves _ (back x hx), Bool.eq_iff_iff, vote_true,
      vote_true, Pass, Pass, other_other hx]
    exact and_comm
  · intro x hx
    rw [(exchange_run c x t).2]
    exact within _ (back x hx)

private theorem comp_transfer (tr : Transfer j i z w)
    (hz : Feasible c R z) (hw : Feasible c R w) :
    Transfer i j (other c z) (other c w) := by
  refine ⟨tr.distinct.symm, ?_, ?_, ?_⟩
  · have := tr.gain
    have := hw.1 i
    unfold other
    omega
  · have := tr.loss
    have := hz.1 j
    unfold other
    omega
  · intro k ki kj
    unfold other
    rw [tr.off k kj ki]

/-- Direct the transfer from a failing endpoint to a passing endpoint.
Here and below j donates one unit to i. -/
private theorem missed_transfer {f : Row m → Bool} (miss : ¬ Sufficient c R f E) :
    ∃ z w i j, i ∉ E ∧ j ∉ E ∧ Feasible c R z ∧ Feasible c R w ∧
      Transfer j i z w ∧ f z ≠ true ∧ f w = true := by
  apply Classical.byContradiction
  intro none
  apply miss
  apply sufficient_iff_covers.mpr
  rintro j i ⟨z, w, hz, hw, tr, flip⟩
  by_cases mj : j ∈ E
  · exact .inl mj
  by_cases mi : i ∈ E
  · exact .inr mi
  apply False.elim
  by_cases bz : f z = true
  · have rev : Transfer i j w z :=
      ⟨tr.distinct.symm, tr.gain, tr.loss, fun k ki kj => (tr.off k kj ki).symm⟩
    exact none ⟨w, z, j, i, mj, mi, hw, hz, rev, fun bw => flip (bz.trans bw.symm), bz⟩
  · have bw : f w ≠ false := fun h => flip ((Bool.eq_false_iff.mpr bz).trans h.symm)
    rw [Ne, Bool.not_eq_false] at bw
    exact none ⟨z, w, i, j, mi, mj, hz, hw, tr, bz, bw⟩

/-- Only the recipient can increase. Its partner cannot be the donor,
since that would keep their sum constant. The old pair then attains the
integer cap, and replacing either entry bounds all outside coordinates. -/
private theorem pair_at_cap (tr : Transfer j i z w) (fail : ¬ Above z u) (pass : Above w u) :
    ∃ a, a ≠ i ∧ a ≠ j ∧ ((z i + z a : Nat) : Int) = u ∧
      ∀ k, k ≠ i → k ≠ a → z k ≤ min (z i) (z a) := by
  have bound (k l : Fin m) (h : k ≠ l) : ((z k + z l : Nat) : Int) ≤ u :=
    Int.le_of_not_gt fun hgt => fail ⟨k, l, h, hgt⟩
  have dec (k : Fin m) (hki : k ≠ i) : w k ≤ z k := by
    by_cases hkj : k = j
    · subst k
      rw [tr.loss]
      omega
    · exact Nat.le_of_eq (tr.off k hkj hki).symm
  have inc : ∃ a, a ≠ i ∧ u < ((w i + w a : Nat) : Int) := by
    obtain ⟨p, q, hpq, big⟩ := pass
    by_cases hpi : p = i
    · subst p
      exact ⟨q, hpq.symm, big⟩
    by_cases hqi : q = i
    · subst q
      exact ⟨p, hpq, by omega⟩
    have := bound p q hpq
    have := dec p hpi
    have := dec q hqi
    omega
  obtain ⟨a, hai, big⟩ := inc
  have := bound a i hai
  have := tr.gain
  have haj : a ≠ j := by
    intro he
    subst a
    have := tr.loss
    omega
  have := tr.off a haj hai
  refine ⟨a, hai, haj, by omega, ?_⟩
  intro k hki hka
  have := bound k i hki
  have := bound k a hka
  exact Nat.le_min.mpr (by omega)

/-- If the second row already passes, its witness can avoid i. A fresh
large column has at least as much second-row mass as the recipient. -/
private theorem avoid_i (large : Large c E d) (jump : Jump c R u E z i j a)
    (pass : Above (other c z) v) : ∃ p q, Other c z v i p q := by
  have replace (r : Fin m) : ∃ k, k ≠ r ∧ k ≠ i ∧ other c z i ≤ other c z k := by
    have free : ∃ k ∈ E, k ≠ a ∧ k ≠ r := by
      apply Classical.byContradiction
      intro h
      have sub : E ⊆ [a, r] := by
        intro k hk
        by_cases hka : k = a
        · simp [hka]
        have hkr : k = r := Decidable.byContradiction fun ne => h ⟨k, hk, hka, ne⟩
        simp [hkr]
      have := large.nd.length_le_of_subset sub
      simp at this
      have := large.len
      have := large.two
      omega
    obtain ⟨k, hk, hka, hkr⟩ := free
    have hki : k ≠ i := fun e => jump.mi (e ▸ hk)
    have := (Nat.le_min.mp (jump.small k hki hka)).1
    have := large.dom k hk i jump.mi
    refine ⟨k, hkr, hki, ?_⟩
    unfold other
    omega
  obtain ⟨p, q, hpq, big⟩ := pass
  by_cases hpi : p = i
  · subst p
    obtain ⟨k, hkq, hki, h⟩ := replace q
    exact ⟨k, q, hki, hpq.symm, hkq, by omega⟩
  by_cases hqi : q = i
  · subst q
    obtain ⟨k, hkp, hki, h⟩ := replace p
    exact ⟨k, p, hki, hpi, hkp, by omega⟩
  exact ⟨p, q, hpi, hqi, hpq, big⟩

private theorem witnesses (large : Large c E d)
    (hz : Feasible c R z) (hw : Feasible c R w) (mi : i ∉ E) (mj : j ∉ E)
    (tr : Transfer j i z w) (fail : ¬ Above z u) (pass : Pass c u v w)
    (order : ¬ Above (other c z) v → c i ≤ c j) :
    ∃ a, Jump c R u E z i j a ∧
      ((∃ h, Both c z v i j h) ∨ ∃ p q, Other c z v i p q) := by
  obtain ⟨a, ai, aj, cap, small⟩ := pair_at_cap tr fail pass.1
  have pos : 0 < z j := by
    rw [tr.loss]
    exact Nat.zero_lt_succ _
  have room : z i + 1 ≤ c i := tr.gain ▸ hw.1 i
  have jump : Jump c R u E z i j a :=
    ⟨hz, mi, mj, tr.distinct.symm, ai, aj, pos, room, cap, small⟩
  refine ⟨a, jump, ?_⟩
  by_cases prev : Above (other c z) v
  · exact .inr (avoid_i large jump prev)
  · obtain ⟨h, hj, hi, vcap, _⟩ := pair_at_cap (comp_transfer tr hz hw) prev pass.2
    exact .inl ⟨h, order prev, hi, hj, by omega⟩

/-- Extract the local data for the lower bound. The first row is chosen
to fail at z. When both rows fail, its recipient is chosen to have the
smaller capacity, allowing either choice in a tie. -/
theorem orient (large : Large c E d) (ok : AdaptiveAtMost c R (vote c u v) d)
    (miss : ¬ Sufficient c R (vote c u v) E) :
    ∃ (R' : Nat) (u' v' : Int) (z : Row m) (i j a : Fin m),
      AdaptiveAtMost c R' (vote c u' v') d ∧ Jump c R' u' E z i j a ∧
      ((∃ h, Both c z v' i j h) ∨ ∃ p q, Other c z v' i p q) := by
  obtain ⟨z, w, i, j, mi, mj, hz, hw, tr, bz, bw⟩ := missed_transfer miss
  have fail : ¬ Pass c u v z := fun p => bz (vote_true.mpr p)
  have pass : Pass c u v w := vote_true.mp bw
  by_cases keep : ¬ Above z u ∧ (¬ Above (other c z) v → c i ≤ c j)
  · obtain ⟨a, jump, cases⟩ := witnesses large hz hw mi mj tr keep.1 pass keep.2
    exact ⟨R, u, v, z, i, j, a, ok, jump, cases⟩
  have fail' : ¬ Above (other c z) v := fun p =>
    keep ⟨fun hp => fail ⟨hp, p⟩, fun np => False.elim (np p)⟩
  have pass' : Pass c v u (other c w) := by
    rw [Pass, other_other hw]
    exact ⟨pass.2, pass.1⟩
  have order' : ¬ Above (other c (other c z)) u → c j ≤ c i := by
    rw [other_other hz]
    intro no
    apply Nat.le_of_not_gt
    intro lt
    exact keep ⟨no, fun _ => Nat.le_of_lt lt⟩
  obtain ⟨a, jump, cases⟩ := witnesses large (other_feasible hz) (other_feasible hw)
    mj mi (comp_transfer tr hz hw) fail' pass' order'
  exact ⟨total c - R, v, u, other c z, j, i, a, exchange_tree hz ok, jump, cases⟩

#print axioms orient

end Transfers
