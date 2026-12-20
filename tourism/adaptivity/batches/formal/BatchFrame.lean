import BatchBase

/-!
# The boundary, the tail and exchange of the two rows
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

namespace Setup

variable (s : Setup c R d u v E p L)
include s

theorem nd_all : (E ++ p :: L).Nodup := s.perm.symm.nodup (List.nodup_finRange m)

theorem nd : E.Nodup := (List.nodup_append.mp s.nd_all).1

theorem mp : p ∉ E :=
  fun hp => (List.nodup_append.mp s.nd_all).2.2 p hp p List.mem_cons_self rfl

theorem ml : p ∉ L :=
  (List.nodup_cons.mp (List.nodup_append.mp s.nd_all).2.1).1

theorem ld : L.Nodup :=
  (List.nodup_cons.mp (List.nodup_append.mp s.nd_all).2.1).2

theorem disj (hi : i ∈ E) : i ∉ L :=
  fun hL => (List.nodup_append.mp s.nd_all).2.2 i hi i (List.mem_cons_of_mem _ hL) rfl

theorem outside (hi : i ∈ L) : i ∉ E := fun he => s.disj he hi

theorem ep (hi : i ∈ E) : i ≠ p := fun eq => s.mp (eq ▸ hi)

theorem lp (hi : i ∈ L) : i ≠ p := fun eq => s.ml (eq ▸ hi)

theorem off (hi : i ∉ E) : i = p ∨ i ∈ L :=
  List.mem_cons.mp ((List.mem_append.mp (s.perm.mem_iff.mpr (List.mem_finRange i))).resolve_left hi)

theorem dom (i) (hi : i ∈ E) (j) (hj : j ∉ E) : c j ≤ c i := by
  rcases s.off hj with rfl | ht
  · exact s.high i hi
  · exact Nat.le_trans (s.low j ht) (s.high i hi)

theorem total_eq (x : Row m) : total x = (E.map x).sum + x p + (L.map x).sum := by
  rw [total, ← (s.perm.map x).sum_nat, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, Nat.add_assoc]

theorem jump (bd : Boundary p L i j) : i ∉ E ∧ j ∉ E ∧ i ≠ j := by
  rcases bd with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
  · exact ⟨s.mp, s.outside hj, (s.lp hj).symm⟩
  · exact ⟨s.outside hi, s.mp, s.lp hi⟩

theorem full (i : Fin m) : i ∈ E ∨ i = p ∨ i ∈ L := by
  by_cases hi : i ∈ E
  · exact .inl hi
  · exact .inr (s.off hi)

end Setup

theorem Boundary.swap (bd : Boundary p L i j) : Boundary p L j i := bd.symm

theorem SamePair.swap (e : SamePair a b i j) : SamePair a b j i := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SamePair]

theorem SamePair.symm (e : SamePair a b i j) : SamePair i j a b := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SamePair]

theorem total_complement (hx : Feasible c R x) :
    R + total (other c x) = total c := by
  rw [← hx.2]
  exact mass_other_sum (fun i _ => hx.1 i)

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
    have := total_complement hz
    have := total_complement hx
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

theorem comp_transfer (tr : Transfer j i z w)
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

theorem Setup.reverse (s : Setup c R d u v E p L) (hz : Feasible c R z) :
    Setup c (total c - R) d v u E p L :=
  ⟨exchange_tree hz s.ok, s.pos, s.len, s.three, s.perm, s.tail, s.high, s.low⟩

/-- Only the recipient can increase. Its partner cannot be the donor,
since that would keep their sum constant. The old pair then attains the
integer cap, and replacing either entry bounds all outside coordinates. -/
theorem pair_at_cap (tr : Transfer j i z w) (fail : ¬ Above z u) (pass : Above w u) :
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

theorem jump_at_cap (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (fail : ¬ Above z u) (pass : Above w u) :
    ∃ a, Jump c R u E z i j a := by
  obtain ⟨ai, aj, ij⟩ := s.jump bd
  obtain ⟨a, ha, hj, cp, small⟩ := pair_at_cap tr fail pass
  exact ⟨a, hz, ai, aj, ij, ha, hj, tr.loss ▸ Nat.zero_lt_succ _,
    tr.gain ▸ hw.1 i, cp, small⟩

theorem move_unit (hx : Feasible c R x) (ij : i ≠ j)
    (pos : 0 < x i) (room : x j + 1 ≤ c j) :
    ∃ y, Feasible c R y ∧ Transfer i j x y := by
  obtain ⟨y, hy, yi, yj, eq⟩ := fill_pair (r := x) (s := x i - 1) hx
    (show [i, j].Nodup by simp [ij]) (List.Perm.refl [i, j]) (fun _ _ => rfl)
    (by simp) (Nat.le_trans (Nat.sub_le _ _) (hx.1 i)) room (by simp; omega)
  exact ⟨y, hy, ij, by omega, yj, fun k ki kj => (eq k ki kj).symm⟩

theorem transfer_agree {Q : List (Fin m)} (tr : Transfer i j x y) (hi : i ∉ Q) (hj : j ∉ Q) :
    Agree Q x y := fun k hk =>
  tr.off k (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk))

#print axioms Setup.reverse
#print axioms jump_at_cap
#print axioms move_unit

end Transfers.Batch
