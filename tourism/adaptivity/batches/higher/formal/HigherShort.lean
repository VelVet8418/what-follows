import HigherShortFixed

/-!
# A short prefix attaining the full ordered gap

When the shortest sufficient prefix has length D + max h k below h + k,
a fixed list attains the adaptive minimum.
-/

namespace Transfers

open Dimension

variable {m : Nat} {c z w : Row m} {R F D P h k : Nat} {u v : Int}
  {E order : List (Fin m)} {i j : Fin m}

namespace Higher

theorem short_oriented (env : Budget c R h k D u v)
    (depth : 2 ≤ D) (short : D < h) (frame : Frame c h k (D-1) E i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (fail : ¬ AboveN z h u) (pass : PassN c h k u v w) :
    ∃ (x : Row m) (O Y : List (Fin m)) (b : Fin m),
      Critical c x R h k D u v O Y b := by
  obtain ⟨A,s,cross⟩ := Dimension.extract_cross hw tr fail pass.1
  have st := Arena.mk env.tree.1 hz frame cross
  have before : AboveN (other c z) k v := by
    apply Classical.byContradiction
    intro no
    obtain ⟨H,t,jump⟩ := Dimension.extract_cross (other_feasible hw)
      (Batch.comp_transfer tr hz hw) no pass.2
    exact simultaneous_budget env st jump
  obtain ⟨Y,Z,prior⟩ := prior_pair st hw tr before pass.2
  obtain ⟨G,U,W,parts⟩ := parts_exists frame.nd A Y
  obtain ⟨x,b,O,pair⟩ := short_fiber env.pos depth short (Solo.mk st hw tr prior parts)
  obtain ⟨a,result⟩ := pair.critical
  exact ⟨x,O,Y,a,result⟩

theorem short_edge (env : Budget c R h k D u v)
    (hf : Minimum c R (voteN c h k u v) F)
    (depth : 2 ≤ D) (dh : D < h) (dk : D < k)
    (frame : Frame c h k (D-1) E i j) (edge : Edge c R (voteN c h k u v) i j) :
    F ≤ D := by
  obtain ⟨x,y,a,b,fr,hx,hy,tr,no,yes⟩ := Dimension.order_edge frame edge
  by_cases before : AboveN x h u
  · have pass : PassN c k h v u (other c y) := by
      rw [PassN,other_other hy]
      exact ⟨yes.2,yes.1⟩
    obtain ⟨r,O,Y,t,p⟩ := short_oriented (env.flip hx) depth dk (exchange_frame fr)
      (other_feasible hx) (other_feasible hy) (Batch.comp_transfer tr hx hy)
      (fun e => no ⟨before,e⟩) pass
    have := Batch.total_complement hx
    have rev := (reverse_minima (by omega) hf env.tree).1
    exact Nat.le_trans (rev.1 O p.sufficient) (Nat.le_of_eq p.ol)
  obtain ⟨r,O,Y,t,p⟩ := short_oriented env depth dh fr hx hy tr before yes
  exact Nat.le_trans (hf.1 O p.sufficient) (Nat.le_of_eq p.ol)

theorem short_missing (pos : ∀ i, 0 < c i) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : order.Perm (List.finRange m)) (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ha : AdaptiveMinimum c R (voteN c h k u v) D)
    (hf : Minimum c R (voteN c h k u v) F) (short : D < min h k)
    (miss : ¬ Sufficient c R (voteN c h k u v) (order.take (D + max h k - 1))) :
    F = D := by
  apply Nat.le_antisymm _ (adaptive_le_fixed ha hf)
  by_cases small : D ≤ 1
  · obtain ⟨q,works,len⟩ := depth_one ha.1 small
    exact Nat.le_trans (hf.1 q works) len
  rw [show D + max h k - 1 = D-1 + max h k by omega] at miss
  obtain ⟨E,i,j,fr,edge⟩ := prefix_edge_of_order (d := D-1) pos hx hy perm sorted miss
  exact short_edge ⟨pos,ha⟩ hf (by omega) (by omega) (by omega) fr edge

end Higher

theorem short_full_prefix_fixed (pos : ∀ i, 0 < c i) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : order.Perm (List.finRange m)) (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ha : AdaptiveMinimum c R (voteN c h k u v) D)
    (hf : Minimum c R (voteN c h k u v) F)
    (hp : PrefixMinimum c R (voteN c h k u v) order P)
    (full : P = D + max h k) (short : P < h+k) :
    F = D := by
  apply Higher.short_missing pos hx hy perm sorted ha hf (by omega)
  intro works
  have := hp.2 _ works
  omega

theorem short_prefix_gap (pos : ∀ i, 0 < c i) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (perm : order.Perm (List.finRange m)) (sorted : order.Pairwise (fun a b => c b ≤ c a))
    (ha : AdaptiveMinimum c R (voteN c h k u v) D)
    (hf : Minimum c R (voteN c h k u v) F)
    (hp : PrefixMinimum c R (voteN c h k u v) order P)
    (short : P < h+k) :
    F ≤ D + max h k - 1 := by
  have upper := hp.2 _ (prefix_sufficient_of_order pos hx hy perm sorted ha.1)
  by_cases full : P = D + max h k
  · have := short_full_prefix_fixed pos hx hy perm sorted ha hf hp full short
    omega
  have bound := hf.1 _ hp.1
  rw [List.length_take] at bound
  omega

#print axioms short_full_prefix_fixed
#print axioms short_prefix_gap

end Transfers
