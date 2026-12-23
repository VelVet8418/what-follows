import SliceCosts
import BatchPrefix

/-!
# A finite capacity range for each positive row total

At the new boundary b' there are k leading positions, the others
have capacity at most b', and no capacity exceeds b' + R.
-/
namespace Transfers.Capacity

variable {m k R : Nat} {c : Row m}

theorem leading_exists (c : Row m) (rank : 1 ≤ k) (room : k ≤ m) :
    ∃ E, ∃ p ∈ E, Leading c k (c p) E := by
  obtain ⟨order,perm,sorted⟩ := Batch.sorted_exists c
  have length : order.length = m := by rw [perm.length_eq,List.length_finRange]
  let A := order.take (k-1)
  have len : A.length = k-1 := List.length_take_of_le (by omega)
  obtain ⟨p,L,last⟩ := List.exists_cons_of_ne_nil
    (show order.drop (k-1) ≠ [] from List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))
  have shape : A ++ p :: L = order := by rw [← last]; exact List.take_append_drop _ _
  rw [← shape] at perm sorted
  obtain ⟨_,tail,before⟩ := List.pairwise_append.mp sorted
  have after := (List.pairwise_cons.mp tail).1
  have per : (A ++ [p] ++ L).Perm (List.finRange m) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using perm
  have nd := per.symm.nodup (List.nodup_finRange _)
  refine ⟨A ++ [p],p,by simp, (List.nodup_append.mp nd).1,
    by simp [len]; omega,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with ha | e
    · exact before i ha p List.mem_cons_self
    rw [List.mem_singleton.mp e]
    exact Nat.le_refl _
  intro i miss
  exact after i ((List.mem_append.mp (per.mem_iff.mpr (List.mem_finRange i))).resolve_left miss)

/-- The second threshold can be arbitrary. The reduction leaves the
first total, first threshold and all column names unchanged. -/
theorem normalized (pos : ∀ i, 0 < c i) (positive : 0 < R) (rank : 1 ≤ k) (room : k ≤ m)
    (h : Nat) (u v : Int) :
    ∃ (c' : Row m) (v' : Int) (E : List (Fin m)) (p : Fin m),
      p ∈ E ∧ Leading c' k (c' p) E ∧ c' p ≤ 2*R ∧
      (∀ i, 0 < c' i ∧ c' i ≤ c' p + R) ∧
      (∀ i j, c i ≤ c j → c' i ≤ c' j) ∧
      Same c c' R (voteN c h k u v) (voteN c' h k u v') := by
  obtain ⟨E,p,mem,lead⟩ := leading_exists c rank room
  obtain ⟨small,order,same⟩ := reduction lead pos positive h u v
  have atp : clip R (c p) c p = min (c p) (2*R) := pivot R (c p)
  refine ⟨clip R (c p) c,translate c E R (c p) v,E,p,mem,?_,?_,?_,order,same⟩
  · rw [atp]; exact lead.clipped R
  · rw [atp]; omega
  intro i
  rw [atp]
  exact ⟨(small i).1,(bounds R (c p) (c i)).2.2⟩

#print axioms leading_exists
#print axioms normalized

end Transfers.Capacity
