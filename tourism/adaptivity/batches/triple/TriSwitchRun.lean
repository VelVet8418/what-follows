import TriSwitchPool
import TriLowerPeak

/-!
# Opposite completions for a selected pair

The successful row is supported on the five columns and the last
position of the independent block. Lowering a hidden peak entry and
raising one hidden zero preserves all replies.
-/

namespace Transfers.Triple.Switch

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

def replies (d t : Nat) := List.replicate (d-3) 0 ++ [t+1]

theorem opposite (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (high : ∀ i ∈ A, t + 1 ≤ α i)
    (same : (A ++ W).Perm (E.take 5)) (subB : B ⊆ E.take 5) (diff : ¬ A ⊆ B)
    (play : Replay (pool E p) (replies d t) z Q w)
    (side : Side A W α B (J R u) Q r) (short : Q.length ≤ d) :
    ∃ x y, Feasible c R x ∧ Feasible c R y ∧ voteN c 3 3 u v x ≠ voteN c 3 3 u v y ∧
      Agree Q x (mix (pool E p) r w) ∧ Agree Q y (mix (pool E p) r w) := by
  let x := mix (pool E p) r w
  have subA : A ⊆ E.take 5 := fun _ h => same.subset (List.mem_append_left _ h)
  have subW : W ⊆ E.take 5 := fun _ h => same.subset (List.mem_append_right _ h)
  have away (i) (hi : i ∈ A) : i ∉ pool E p := pool_miss s (subA hi)
  have off (i) (hi : i ∉ pool E p) : x i = r i := mix_off _ _ hi
  have inside (i) (hi : i ∈ pool E p) : x i = w i := mix_in _ _ hi
  have xa : Agree A x α := by
    intro i hi
    rw [off i (away i hi),side.2.written.2 i (n.aw i hi)]
    simp [base,hi]
  have stamp : Replay W [J R u,0,0] x Q x := by
    obtain ⟨P,F,tr,vals,_⟩ := side.2
    refine ⟨P,F,tr,?_,fun _ _ => rfl⟩
    rw [List.map_congr_left (g := r) (fun i hi =>
      off i (pool_miss s (subW (tr.perm.subset hi)))),vals]
  have wsum : (W.map x).sum = J R u := by simpa using stamp.written.1.sum_nat
  have budget := j_le_k s up n
  have jt := Nat.le_trans budget (up.k_le_t n)
  have low (i) (hi : i ∈ W) : x i ≤ t := by
    have := Batch.cell_le_mass x hi
    omega
  obtain ⟨g,U,perm,values,wg,paid⟩ := Replay.last
    (S := List.replicate (d - 3) 0) (a := t+1) play
  have gm := perm.subset List.mem_cons_self
  have xg := (inside _ gm).trans wg
  have ga : g ∉ A := fun h => away _ h gm
  have gw : g ∉ W := fun h => pool_miss s (subW h) gm
  have zeros (i) (hi : i ∈ U) : x i = 0 := by
    rw [inside i (perm.subset (List.mem_cons_of_mem _ hi))]
    have := List.mem_map_of_mem (f := w) hi
    rw [values] at this
    exact (List.mem_replicate.mp this).2
  have empty (i) (ig : i ≠ g) (ia : i ∉ A) (iw : i ∉ W) : x i = 0 := by
    by_cases im : i ∈ pool E p
    · exact zeros i ((List.mem_cons.mp (perm.mem_iff.mpr im)).resolve_left ig)
    rw [off i im,side.2.written.2 _ iw]
    simp [base,ia]
  have clean := List.nodup_cons.mpr ⟨ga,n.ad⟩
  have cut : One.Cut x 3 t (u+1) (g :: A) := by
    refine ⟨clean,by rw [List.length_cons,n.la],?_,?_,?_⟩
    · rw [List.map_cons,List.sum_cons,xg,List.map_congr_left xa]
      have := n.cap
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | ha
      · omega
      rw [xa i ha]
      exact n.order _ ha
    · intro i hi
      by_cases hw : i ∈ W
      · exact low _ hw
      simp only [List.mem_cons,not_or] at hi
      rw [empty i hi.1 hi.2 hw]
      exact Nat.zero_le _
  have hx : Feasible c R x := by
    constructor
    · intro i
      by_cases ig : i = g
      · rw [ig,xg]
        exact Nat.le_trans n.room (pool_high s gm)
      by_cases ia : i ∈ A
      · rw [xa i ia]; exact n.fit i ia
      by_cases iw : i ∈ W
      · exact Nat.le_trans (Nat.le_succ_of_le (low i iw))
          (Nat.le_trans n.room (s.high i (n.we iw)))
      rw [empty i ig ia iw]
      exact Nat.zero_le _
    · have clean' := append_nd clean n.wd (fun _ hi =>
        (List.mem_cons.mp hi).elim (fun e => e.symm ▸ gw) (fun ha => n.aw _ ha))
      have zero (i) (hi : i ∉ (g :: A) ++ W) : x i = 0 := by
        simp only [List.mem_append,List.mem_cons,not_or] at hi
        exact empty i hi.1.1 hi.1.2 hi.2
      rw [Batch.total_supported clean' zero,List.map_append,List.sum_append,wsum,
        List.map_cons,List.sum_cons,xg,List.map_congr_left xa,Nat.add_comm (t+1)]
      exact (n.j_eq s).symm
  have yes := voteN_true.mpr (show PassN c 3 3 u v x from
    ⟨cut.passes,W,n.wd,n.lw,(witness_iff hx n.v_lt).mpr (by omega)⟩)
  have large : ∃ i ∈ g :: A, t < x i ∧ i ∉ Q := by
    by_cases seen : g ∈ Q
    · obtain ⟨i,hi,miss⟩ := donor s n subA subB diff side (paid seen) short
      exact ⟨i,List.mem_cons_of_mem _ hi,by rw [xa i hi]; exact high i hi,miss⟩
    exact ⟨g,List.mem_cons_self,by omega,seen⟩
  have tail (i) (hi : i ∈ L) : x i = 0 := empty i
    (fun e => pool_outside s gm (e ▸ hi))
    (fun h => s.disj (n.ae h) hi) (fun h => s.disj (n.we h) hi)
  obtain ⟨i,hi,big,iq⟩ := large
  obtain ⟨j,jq,zero⟩ := receiver s n subW perm stamp zeros tail short
  have := n.pos
  have hj : j ∉ g :: A := fun h => by have := cut.high _ h; omega
  obtain ⟨y,hy,no,agree⟩ := lower_peak hx cut hi big hj (by omega)
    (by rw [zero]; exact s.pos j) iq jq
  exact ⟨x,y,hx,hy,fun eq => no (voteN_true.mp (eq.symm.trans yes)).1,fun _ _ => rfl,agree⟩

#print axioms opposite

end Transfers.Triple.Switch
