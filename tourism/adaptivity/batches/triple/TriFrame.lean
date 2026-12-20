import TriBase

/-!
# Boundary locations and complementary answers
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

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

theorem jump (bd : Batch.Boundary p L i j) : i ∉ E ∧ j ∉ E ∧ i ≠ j := by
  rcases bd with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
  · exact ⟨s.mp, s.outside hj, (s.lp hj).symm⟩
  · exact ⟨s.outside hi, s.mp, s.lp hi⟩

theorem full (i : Fin m) : i ∈ E ∨ i = p ∨ i ∈ L := by
  by_cases hi : i ∈ E
  · exact .inl hi
  · exact .inr (s.off hi)

end Setup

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
    (ok : AdaptiveAtMost c R (voteN c 3 3 u v) d) :
    AdaptiveAtMost c (total c - R) (voteN c 3 3 v u) d := by
  have back (x) (hx : Feasible c (total c - R) x) : Feasible c R (other c x) := by
    have := Batch.total_complement hz
    have := Batch.total_complement hx
    exact ⟨fun _ => Nat.sub_le _ _, by omega⟩
  obtain ⟨t, solves, within⟩ := ok
  refine ⟨exchange c t, ?_, ?_⟩
  · intro x hx
    rw [(exchange_run c x t).1, solves _ (back x hx), Bool.eq_iff_iff, voteN_true,
      voteN_true, PassN, PassN, other_other hx]
    exact and_comm
  · intro x hx
    rw [(exchange_run c x t).2]
    exact within _ (back x hx)

theorem Setup.reverse (s : Setup c R d u v E p L) (hz : Feasible c R z) :
    Setup c (total c - R) d v u E p L :=
  ⟨exchange_tree hz s.ok, s.pos, s.len, s.three, s.perm, s.tail, s.high, s.low, s.sorted⟩

theorem Setup.five (s : Setup c R d u v E p L) : 5 ≤ E.length := by
  rw [s.len]
  have := s.three
  omega

#print axioms Setup.reverse

end Transfers.Triple
