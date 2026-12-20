import CompactSharp

/-!
# Fixing the size and the two query minima

The ordinary prefix bound uses a frame with d + max h k positions before
the transfer. Here that count is one smaller, while the tree budget stays d.
We retain the fixed-list hypothesis when exchanging the two rows.
-/

namespace Transfers.Dimension

variable {m : Nat} {c x z w : Row m} {R h k d s r : Nat} {u v : Int}
variable {i j : Fin m} {E A H Y : List (Fin m)}

structure Limit (c : Row m) (R h k d : Nat) (u v : Int) : Prop where
  pos : ∀ t, 0 < c t
  small : m ≤ h + k
  depth : 2 ≤ d
  fixed : Minimum c R (voteN c h k u v) (d + max h k)
  tree : AdaptiveMinimum c R (voteN c h k u v) d

theorem Limit.flip (lim : Limit c R h k d u v) (hz : Feasible c R z) :
    Limit c (total c - R) k h d v u := by
  have tot := Batch.total_complement hz
  obtain ⟨hf,ha⟩ := reverse_minima (by omega) lim.fixed lim.tree
  rw [Nat.max_comm] at hf
  exact ⟨lim.pos, by rw [Nat.add_comm]; exact lim.small, lim.depth, hf, ha⟩

theorem Limit.boundary (lim : Limit c R h k d u v) (hx : 2 ≤ h) (hy : 2 ≤ k) :
    ∃ E i j, Frame c h k (d-1) E i j ∧ Edge c R (voteN c h k u v) i j := by
  apply prefix_edge lim.pos hx hy
  intro works
  have := lim.fixed.1 _ works
  have := length_largestColumns c (d-1 + max h k)
  have := lim.depth
  omega

theorem frame_size (f : Frame c h k (d-1) E i j) :
    E.length + 2 ≤ m := by
  have nd : (i :: j :: E).Nodup := by simp [f.ij, f.mi, f.mj, f.nd]
  have sub : i :: j :: E ⊆ List.finRange m := fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

theorem Limit.short (lim : Limit c R h k d u v) (f : Frame c h k (d-1) E i j) :
    d < h ∧ d < k := by
  have := frame_size f
  have := f.target
  have := lim.small
  omega

/-- The local data used in reply rules. The adaptive budget is independent
of the prefix parameter in the frame. -/
structure Arena (c z : Row m) (R h k d : Nat) (u v : Int)
    (E : List (Fin m)) (i j : Fin m) (A : List (Fin m)) (s : Nat) : Prop where
  ok : AdaptiveAtMost c R (voteN c h k u v) d
  hz : Feasible c R z
  frame : Frame c h k (d-1) E i j
  jump : Cross c z h u i j A s

theorem Arena.positive (st : Arena c z R h k d u v E i j A s) : 0 < s :=
  Nat.lt_of_lt_of_le st.jump.pos (st.jump.small j st.frame.ij.symm st.jump.mj)

theorem Arena.count (st : Arena c z R h k d u v E i j A s) :
    d + max h k ≤ E.length + 1 := by
  have := st.frame.target
  omega

/-- Reverse the endpoint order within the same row. -/
theorem reverse_frame (f : Frame c h k d E i j) : Frame c h k d E j i := by
  refine ⟨f.hx, f.hy, f.nd, f.target, f.mj, f.mi, f.ij.symm, ?_, ?_⟩
  · intro t ht
    exact ⟨(f.dom t ht).2, (f.dom t ht).1⟩
  · intro t ht tj ti
    exact ⟨(f.tail t ht ti tj).2, (f.tail t ht ti tj).1⟩

theorem exchange_frame (f : Frame c h k d E i j) : Frame c k h d E j i := by
  have rev := reverse_frame f
  refine ⟨rev.hy, rev.hx, rev.nd, ?_, rev.mi, rev.mj, rev.ij, rev.dom, rev.tail⟩
  rw [Nat.max_comm]
  exact rev.target

/-- Only the depth optimum and positivity are needed to reverse an arena.
The number of columns and the length of a fixed list play no role here. -/
structure Budget (c : Row m) (R h k d : Nat) (u v : Int) : Prop where
  pos : ∀ t, 0 < c t
  tree : AdaptiveMinimum c R (voteN c h k u v) d

theorem Limit.budget (lim : Limit c R h k d u v) : Budget c R h k d u v :=
  ⟨lim.pos, lim.tree⟩

theorem Budget.flip (lim : Budget c R h k d u v) (hz : Feasible c R z) :
    Budget c (total c - R) k h d v u := by
  have tot := Batch.total_complement hz
  have fixed := fixed_list_minimum (R := R) (f := voteN c h k u v) lim.pos
  exact ⟨lim.pos, (reverse_minima (by omega) fixed lim.tree).2⟩

theorem flip_budget (lim : Budget c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cross : Cross c (other c z) k v j i H r) :
    Arena c (other c z) (total c - R) k h d v u E j i H r :=
  ⟨(lim.flip st.hz).tree.1, other_feasible st.hz, exchange_frame st.frame, cross⟩

theorem flip_arena (lim : Limit c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cross : Cross c (other c z) k v j i H r) :
    Arena c (other c z) (total c - R) k h d v u E j i H r :=
  ⟨(lim.flip st.hz).tree.1, other_feasible st.hz, exchange_frame st.frame, cross⟩

theorem all_columns {L : List (Fin m)} (nd : L.Nodup) (len : L.length = m) :
    ∀ a, a ∈ L := by
  intro a
  apply Decidable.byContradiction
  intro miss
  have sub : a :: L ⊆ List.finRange m := fun _ _ => List.mem_finRange _
  have := (List.nodup_cons.mpr ⟨miss, nd⟩).length_le_of_subset sub
  simp [len] at this
  omega

theorem nodup_size {L : List (Fin m)} (nd : L.Nodup) : L.length ≤ m := by
  have sub : L ⊆ List.finRange m := fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

end Transfers.Dimension
