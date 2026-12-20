import DimSupportEnd

/-!
# The minimum dimension for the full fixed-list saving

For ranks h,k ≥ 2, a saving of max h k is possible in exactly the
dimensions m ≥ h + k + 1. The necessity argument uses positive
integral capacities and allows arbitrary integer strict caps.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R h k F D : Nat} {u v : Int}

namespace Dimension

theorem Limit.impossible (lim : Limit c R h k D u v)
    (hx : 2 ≤ h) (hy : 2 ≤ k) : False := by
  obtain ⟨E,i,j,fr,edge⟩ := lim.boundary hx hy
  obtain ⟨R',h',k',u',v',z,i',j',A,s,back,st,cases⟩ := orient fr lim edge
  rcases cases with ⟨w,hw,tr,old,new⟩ | ⟨H,r,cy⟩
  · obtain ⟨Y,Z,pre⟩ := prior_pair st hw tr old new
    obtain ⟨G,U,W,parts⟩ := parts_exists st.frame.nd A Y
    have sh := Solo.mk st hw tr pre parts
    exact (to_corner back sh).toSupport.impossible
  exact simultaneous back st cy

end Dimension

/-- At or below the sum of the two ranks the full gap is impossible. -/
theorem dimension_gap (pos : ∀ i, 0 < c i) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (small : m ≤ h + k) (hf : Minimum c R (voteN c h k u v) F)
    (ha : AdaptiveMinimum c R (voteN c h k u v) D) :
    F ≤ D + max h k - 1 := by
  apply Nat.le_of_not_gt
  intro large
  have := rank_gap pos hx hy hf ha
  have eq : F = D + max h k := by omega
  have depth : 2 ≤ D := by
    apply Nat.le_of_not_gt
    intro one
    obtain ⟨q,works,len⟩ := depth_one ha.1 (by omega)
    have := hf.1 q works
    omega
  rw [eq] at hf
  exact Dimension.Limit.impossible ⟨pos,small,depth,hf,ha⟩ hx hy

/-- The smallest dimension attaining the general rank bound is h + k + 1.
Both row totals can be required to be positive. -/
theorem full_saving_iff (m h k : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) :
    (∃ (c : Row m) (R : Nat) (u v : Int) (F D : Nat),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) F ∧
      AdaptiveMinimum c R (voteN c h k u v) D ∧ F - D = max h k) ↔
    h + k + 1 ≤ m := by
  constructor
  · rintro ⟨c,R,u,v,F,D,pos,_,_,hf,ha,eq⟩
    apply Nat.le_of_not_gt
    intro small
    have := dimension_gap pos hx hy (by omega) hf ha
    omega
  intro size
  obtain ⟨R,u,v,pos,lo,hi,hf,ha,_⟩ := compact_matching m h k 4 hx hy (by decide) size
  exact ⟨_,R,u,v,h+k,min h k,pos,lo,hi,hf,ha,by omega⟩

#print axioms Dimension.Limit.impossible
#print axioms dimension_gap
#print axioms full_saving_iff

end Transfers
