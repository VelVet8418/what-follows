import SevenWidePair
namespace Transfers.SevenTight
open SevenSmall ThirdPosition
variable {R : Nat} {c x y z : Row 7} {V : Int} {i j : Col} {Q M : List Col}

theorem Wide.both_tail (g : Wide c R V) (hx : Feasible c R x)
    (yes : label c R V x = true) (a : 0 < x 5) (b : 0 < x 6) :
    ∃ i ∈ core, 0 < x i ∧ (i ≠ 4 → Edge c V i 4) := by
  obtain ⟨⟨E,ne,le,full⟩,W,nw,lw,high⟩ := voteN_true.mp yes
  have fe := present hx ne full a
  have se := present hx ne full b
  have apart := g.toOrdered.tail_apart g.lower (by decide : (5 : Col) ∉ core) fe hx ne le
    (by omega) nw lw high
  have live : ∃ i ∈ core, 0 < x i := by
    apply Classical.byContradiction
    intro no
    have stop (l) (hl : l ∉ [(5 : Col),6]) : x l = 0 :=
      Nat.eq_zero_of_not_pos (fun h => no ⟨l,(by decide : ∀ r : Col, r ∉ [5,6] → r ∈ core) l hl,h⟩)
    have total := Batch.total_supported (by decide : [(5 : Col),6].Nodup) stop
    have tail := g.tail g.low
    simp only [ite_eq_right (by decide : (4 : Nat) ≠ 3)] at tail
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at total
    have := g.desc 4 6 (by decide)
    have := hx.1 5
    have := hx.1 6
    have := hx.2
    omega
  obtain ⟨i,hi,pos⟩ := live
  refine ⟨i,hi,pos,?_⟩
  intro ne4
  have diff := (by decide : ∀ i : Col, i ∈ core → i ≠ 5 ∧ i ≠ 6) i hi
  have nd : [i,5,6].Nodup := by simp [diff.1,diff.2]
  have ie := present hx ne full pos
  have sub : [i,5,6] ⊆ E := by simp [List.cons_subset,ie,fe,se]
  have back := Gap.reverse_sub nd sub (by rw [le]; exact Nat.le_refl _)
  have fit := Gap.mass_sub ne back x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fit
  have := g.desc 4 6 (by decide)
  have := hx.1 5
  have := hx.1 6
  have := hx.1 i
  apply g.edge hi (by decide) ne4 (by omega)
  obtain ⟨k,hk,kw,ki,_⟩ := g.toOrdered.promote lw 5 i (apart _ fe) diff.1.symm
  have lead := core_leading g.toOrdered
  have nw' : (i :: k :: W).Nodup := by simp [nw,ki.symm,kw,apart _ ie]
  have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo nw'
    (by rw [List.length_cons,List.length_cons,lw,lead.len]; decide)
  have weak := Six.sum_mono (other c x) c W (fun _ _ => Nat.sub_le _ _)
  have := g.desc k 4 ((by decide : ∀ k : Col, k ∈ core → k ≤ 4) k hk)
  simp only [List.map_cons,List.sum_cons] at ub
  unfold mass
  omega

theorem Wide.zero_branch (g : Wide c R V) (p : Partition Q [i,j])
    (e : Edge c V i j) (four : (4 : Col) ∈ Q)
    (closed : ∀ a b, Edge c V a b → a ∈ Q → b ∈ Q)
    (empty : ∀ k ∈ Q, z k = 0) : SolvesBranch c R V Q [i,j] z := by
  refine ⟨[5,6],Nat.le_refl _,?_⟩
  intro x y hx hy ax ay read yes
  have unit : y 5 = 0 ∨ y 6 = 0 := by
    by_cases a : 0 < x 5
    · by_cases b : 0 < x 6
      · obtain ⟨k,_,pos,mark⟩ := g.both_tail hx yes a b
        have miss : k ∉ Q := by
          intro h
          have := ax k h
          have := empty k h
          omega
        have ne : k ≠ 4 := fun h => miss (h ▸ four)
        exact False.elim (miss (closed _ _ (mark ne).symm four))
      exact .inr (by rw [← read 6 (by simp)]; omega)
    exact .inl (by rw [← read 5 (by simp)]; omega)
  obtain ⟨t,ht,off⟩ : ∃ t : Col, t ∉ core ∧ ∀ k, k ∉ [i,j,t] → y k = 0 := by
    have cover (k) (ki : k ≠ i) (kj : k ≠ j) (hc : k ∈ core) : y k = 0 := by
      have hq := (p.cover k hc).resolve_right (by simp [ki,kj])
      exact (ay k hq).trans (empty k hq)
    rcases unit with h|h
    · refine ⟨6,by decide,?_⟩
      intro k hk
      simp at hk
      by_cases hc : k ∈ core
      · exact cover k hk.1 hk.2.1 hc
      rw [show k=5 from (by decide : ∀ k : Col, k ∉ core → k ≠ 6 → k=5) k hc hk.2.2,h]
    refine ⟨5,by decide,?_⟩
    intro k hk
    simp at hk
    by_cases hc : k ∈ core
    · exact cover k hk.1 hk.2.1 hc
    rw [show k=6 from (by decide : ∀ k : Col, k ∉ core → k ≠ 5 → k=6) k hc hk.2.2,h]
  have it : i ≠ t := fun h => ht (h ▸ e.left)
  have jt : j ≠ t := fun h => ht (h ▸ e.right)
  have nd : [i,j,t].Nodup := by simp [e.ne,it,jt]
  obtain ⟨W,nw,len,wi,wj,sub,high⟩ := e.disjoint
  have same : W.map (other c y) = W.map c := by
    apply List.map_congr_left
    intro k hk
    have ki : k ≠ i := fun h => wi (h ▸ hk)
    have kj : k ≠ j := fun h => wj (h ▸ hk)
    have kt : k ≠ t := fun h => ht (h ▸ sub hk)
    simp [other,off k (by simp [ki,kj,kt])]
  refine voteN_true.mpr ⟨⟨[i,j,t],nd,rfl,?_⟩,W,nw,len,by rw [same]; omega⟩
  have := Batch.total_supported nd off
  have := hy.2
  omega

#print axioms Wide.zero_branch
end Transfers.SevenTight
