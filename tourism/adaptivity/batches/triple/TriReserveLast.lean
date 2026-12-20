import TriSplit

/-!
# The last credited reply is hidden until all questions have been paid
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

variable {S : List Nat}

theorem Trace.last (tr : Trace Q M P F) (vals : (P ++ F).map r = S ++ [a]) :
    ∃ g U, (g :: U).Perm M ∧ U.map r = S ∧ r g = a ∧ (g ∈ Q → M ⊆ Q) := by
  have len := congrArg List.length vals
  rw [List.length_map,List.length_append,List.length_append,List.length_singleton] at len
  obtain ⟨g,tail⟩ := List.length_eq_one_iff.mp
    (show ((P ++ F).drop S.length).length = 1 by
      rw [List.length_drop,List.length_append]; omega)
  let U := (P ++ F).take S.length
  have cut : U ++ [g] = P ++ F := by
    rw [← tail]
    exact List.take_append_drop _ _
  have same := (congrArg (List.map r) cut).trans vals
  rw [List.map_append, List.map_cons, List.map_nil, List.append_singleton_inj] at same
  have perm : (g :: U).Perm (U ++ [g]) := List.perm_append_comm (l₁ := [g]) (l₂ := U)
  refine ⟨g,U,perm.trans ((List.Perm.of_eq cut).trans tr.perm),same.1,same.2,?_⟩
  intro asked i hi
  by_cases empty : F = []
  · have mem := tr.perm.mem_iff.mpr hi
    rw [empty,List.append_nil] at mem
    exact tr.asked mem
  have pos := List.length_pos_iff.mpr empty
  have seen : g ∈ (P ++ F).drop S.length := by simp [tail]
  have high : P.length ≤ S.length := by omega
  rw [show S.length = P.length + (S.length - P.length) by omega,
    ← List.drop_drop, List.drop_left] at seen
  exact False.elim (tr.free g (List.mem_of_mem_drop seen) asked)

theorem Replay.last {a : Nat} (h : Replay M (S ++ [a]) z Q r) :
    ∃ g U, (g :: U).Perm M ∧ U.map r = S ∧ r g = a ∧ (g ∈ Q → M ⊆ Q) := by
  obtain ⟨_,_,tr,vals,_⟩ := h
  exact tr.last vals

theorem Replay.rearrange {a : Nat} (h : Replay M (S ++ [a]) z Q r)
    (hz : Feasible c R z) (nd : M.Nodup)
    (sum : (M.map z).sum = S.sum + a)
    (fit : ∀ i ∈ M, a ≤ c i ∧ ∀ n ∈ S, n ≤ c i) : Feasible c R r := by
  have done := h.written
  refine ⟨?_,(total_eq_of_partial_sum nd done.2 ?_).trans hz.2⟩
  · intro i
    by_cases hi : i ∈ M
    · have mem := done.1.mem_iff.mp (List.mem_map_of_mem (f := r) hi)
      rw [List.mem_append, List.mem_singleton] at mem
      rcases mem with h | e
      · exact (fit i hi).2 _ h
      · rw [e]
        exact (fit i hi).1
    · rw [done.2 i hi]
      exact hz.1 i
  · rw [done.1.sum_nat, List.sum_append, sum]
    simp

#print axioms Replay.last
#print axioms Replay.rearrange

end Transfers.Triple
