import JointRich

/-!
# Joint failure when one exclusive part has spare room

Name as first row the row used for replies. All tied companions in U
can be assigned to new places. If that many extra questions do not yet
suffice, one of the larger companions is still unasked and can donate.
-/

namespace Transfers

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
  {A H E G U W : List (Fin m)} {i j : Fin m}

/-- This form needs no global order on the unused columns, so it also
applies when a third column has replaced one end of the transfer. -/
theorem joint_sparse_aux
    (ok : AdaptiveAtMost c R (voteN c h k u v) d) (hz : Feasible c R z)
    (jump : Cross c z h u i j A s) (second : Cross c (other c z) k v j i H t)
    (ij : i ≠ j) (ng : G.Nodup) (nu : U.Nodup)
    (g : ∀ a ∈ G, a ≠ i ∧ a ≠ j ∧ a ∉ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a)
    (part : ∀ a ∈ U, a ∈ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a)
    (fit : s ≤ c j) (size : d ≤ G.length + U.length)
    (low : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ w ∈ H, w ∉ A ∧ w ∉ Q ∧ z w < s ∧ s ≤ c w) : False := by
  let tied := fun a : Fin m => decide (a ∈ U ∧ z a = s)
  let K := A.filter tied
  let F := A.filter (fun a => !tied a)
  have split : (K ++ F).Perm A := List.filter_append_perm tied A
  have move : ∀ a ∈ K, a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a ∧ z a = s := by
    intro a ha
    have cond : a ∈ U ∧ z a = s := of_decide_eq_true (List.mem_filter.mp ha).2
    obtain ⟨_, miss, tx, donor⟩ := part a cond.1
    exact ⟨miss, tx, donor, cond.2⟩
  let e := d - (G.length + K.length)
  have extra : Joint.Extra c z F H s e := by
    right
    intro Q short
    unfold e at short
    obtain ⟨a, ha, outside⟩ := untouched (Q := Q ++ K) nu (by rw [List.length_append]; omega)
    rw [List.mem_append, not_or] at outside
    obtain ⟨aa, ah, _, _⟩ := part a ha
    have af : a ∈ F := (List.mem_append.mp (split.mem_iff.mpr aa)).resolve_left outside.2
    have not_tied : z a ≠ s := by
      intro eq
      exact outside.2 (by simp [K, tied, aa, ha, eq])
    have := jump.high a aa
    obtain ⟨w, wh, wa, wq, small, room⟩ := low Q (by omega)
    exact ⟨⟨a, af, ah, outside.1, by omega⟩,
      ⟨w, wh, fun wf => wa (List.mem_filter.mp wf).1, wq, small, room⟩⟩
  have bound := Joint.schedule_bound ok hz jump second ij ng g split move fit extra
  unfold e at bound
  omega

/-- Use the two exclusive groups in the original prefix after naming
the reply row first. The tie value must fit at both endpoints. -/
theorem joint_sparse (stage : Stage c z R h k d u v E i j A s)
    (second : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (size : d + 1 ≤ G.length + U.length)
    (low : ∀ Q : List (Fin m), Q.length < d - G.length → ∃ w ∈ W, w ∉ Q ∧ z w < s)
    (fit : s ≤ c j) : False := by
  apply joint_sparse_aux stage.ok stage.hz stage.jump second stage.frame.ij
    parts.ng parts.nu (Joint.free_places stage parts) _ fit (by omega)
  · intro Q short
    obtain ⟨w, hw, wq, small⟩ := low Q short
    obtain ⟨we, wa, wh⟩ := (parts.w w).mp hw
    have room := Nat.le_trans stage.jump.room (stage.frame.dom w we).1
    exact ⟨w, wh, wa, wq, small, Nat.le_trans (Nat.le_succ_of_le stage.jump.low) room⟩
  · intro a ha
    obtain ⟨ae, aa, ah⟩ := (parts.u a).mp ha
    obtain ⟨ci, cj⟩ := stage.frame.dom a ae
    exact ⟨aa, ah, Nat.le_trans stage.jump.room ci, cj⟩

#print axioms joint_sparse_aux
#print axioms joint_sparse

end Transfers
