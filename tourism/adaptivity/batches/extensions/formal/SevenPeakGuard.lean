import SevenPeakShort

/-!
# Reading positions 3 through 6 except on one reply class
-/
namespace Transfers.SevenTight

variable {R : Nat} {c x y : Row 7} {V : Int} {i j k : Fin 7}
variable {W : List (Fin 7)}

theorem total7 (x : Row 7) :
    total x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
  unfold total
  rw [show List.finRange 7 = [(0 : Fin 7),1,2,3,4,5,6] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem present (hx : Feasible c R x) (nd : W.Nodup)
    (full : ↑R - 1 < (mass x W : Int)) (hi : 0 < x i) : i ∈ W := by
  apply Decidable.byContradiction
  intro h
  unfold mass at full
  have := Gap.outside_zero nd (by have := hx.2; omega : total x ≤ (W.map x).sum) h
  omega

theorem no_four (hx : Feasible c R x) (yes : label c R V x = true)
    (nd : W.Nodup) (len : W.length = 4) (big : ∀ i ∈ W, 0 < x i) : False := by
  obtain ⟨⟨L,nl,ll,high⟩,_⟩ := voteN_true.mp yes
  have sub : W ⊆ L := fun i hi => present hx nl high (big i hi)
  have := nd.length_le_of_subset sub
  omega

theorem Exceptional.two (g : Exceptional c R V)
    (hx : Feasible c R x) (yes : label c R V x = true) :
    x 0+x 1 ≤ 1 := by
  obtain ⟨_,L,nl,ll,high⟩ := voteN_true.mp yes
  obtain ⟨ok,allow⟩ := g.toOrdered.allowance (Int.le_of_eq g.near) hx nl ll high
  have one := g.toOrdered.required nl ll ok g.need
  have zero := g.toOrdered.required nl ll ok (i := 0) (by
    have := g.desc 0 1 (by decide)
    have := g.need
    omega)
  have next := nl.mem_erase_iff.mpr (And.intro (by decide : (1 : Fin 7) ≠ 0) one)
  unfold mass at allow
  rw [Batch.list_mass x zero,Batch.list_mass x next] at allow
  omega

theorem Exceptional.hidden (g : Exceptional c R V)
    (hx : Feasible c R x) (yes : label c R V x = true) :
    x 0+x 1+x 6 ≤ 1 := by
  have small := g.two hx yes
  have := hx.1 6
  have := g.last
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨i,hi,xi⟩ : ∃ i ∈ [(0 : Fin 7),1], x i = 1 := by
    by_cases z : x 0 = 1
    · exact ⟨0,by decide,z⟩
    exact ⟨1,by decide,by omega⟩
  obtain ⟨⟨L,nl,ll,high⟩,_⟩ := voteN_true.mp yes
  have mi := present (i := i) hx nl high (by omega)
  have m6 := present (i := 6) hx nl high (by omega)
  have h6 := nl.mem_erase_iff.mpr (And.intro (by simp at hi; omega : (6 : Fin 7) ≠ i) m6)
  have len : ((L.erase i).erase 6).length = 1 := by
    rw [List.length_erase_of_mem h6,List.length_erase_of_mem mi,ll]
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp len
  rw [Batch.list_mass x mi,Batch.list_mass x h6,hk] at high
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at high
  have lower := g.long
  have := g.pos 2
  by_cases low : k ≤ 1
  · have z : k = 0 ∨ k = 1 := by omega
    rcases z with rfl|rfl <;> omega
  have := g.desc 2 k (by omega)
  have := hx.1 k
  omega

def OpenReply (c x : Row 7) : Prop := c 4 = c 2 ∨ x 2 = 0 ∨ x 3 = 0

theorem Exceptional.zero (g : Exceptional c R V)
    (hx : Feasible c R x) (yes : label c R V x = true)
    (open' : OpenReply c x) (small : 0 < x 0+x 1+x 6) :
    ∃ k ∈ [(2 : Fin 7),3,4], c k = c 2 ∧ x k = 0 := by
  rcases open' with h|h|h
  · by_cases e2 : x 2 = 0
    · exact ⟨2,by decide,rfl,e2⟩
    by_cases e3 : x 3 = 0
    · exact ⟨3,by decide,g.tie.symm,e3⟩
    refine ⟨4,by decide,h,?_⟩
    apply Decidable.byContradiction
    intro e4
    obtain ⟨i,hi,xi⟩ : ∃ i ∈ [(0 : Fin 7),1,6], 0 < x i := by
      by_cases a : 0 < x 0
      · exact ⟨0,by decide,a⟩
      by_cases b : 0 < x 1
      · exact ⟨1,by decide,b⟩
      exact ⟨6,by decide,by omega⟩
    have nd := (by decide : ∀ i : Fin 7, i ∈ [0,1,6] → [i,2,3,4].Nodup) i hi
    apply no_four hx yes nd rfl
    intro l hl
    simp at hl
    rcases hl with rfl|rfl|rfl|rfl <;> omega
  · exact ⟨2,by decide,rfl,h⟩
  exact ⟨3,by decide,g.tie.symm,h⟩

theorem Exceptional.witness (g : Exceptional c R V) (hx : Feasible c R x)
    (hk : k ∈ [(2 : Fin 7),3,4]) (eq : c k = c 2) (low : x 0+x 1+x k ≤ 1) :
    AboveN (other c x) 3 (V-1) := by
  have nd := (by decide : ∀ k : Fin 7, k ∈ [2,3,4] → [0,1,k].Nodup) k hk
  refine ⟨_,nd,rfl,?_⟩
  have near := g.near
  have balance := mass_other_sum (U := [0,1,k]) (x := x) (c := c) (fun l _ => hx.1 l)
  simp only [mass,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at balance near ⊢
  omega

theorem Exceptional.transport (g : Exceptional c R V) (hx : Feasible c R x)
    (hy : Feasible c R y) (tr : Transfer i j x y)
    (hi : i ∉ [(2 : Fin 7),3,4,5]) (hj : j ∉ [(2 : Fin 7),3,4,5])
    (open' : OpenReply c x) (yes : label c R V x = true) : label c R V y = true := by
  have one := g.hidden hx yes
  have loss := tr.loss
  have small : 0 < x 0+x 1+x 6 ∧ x i ≤ 1 := by
    have h := (by decide : ∀ i : Fin 7, i ∉ [2,3,4,5] → i = 0 ∨ i = 1 ∨ i = 6) i hi
    rcases h with rfl|rfl|rfl <;> omega
  obtain ⟨k,hk,ck,xk⟩ := g.zero hx yes open' small.1
  have agree := Batch.transfer_agree tr hi hj
  have plus : y 0+y 1+y 6 ≤ 1 := by
    have := agree 2 (by decide)
    have := agree 3 (by decide)
    have := agree 4 (by decide)
    have := agree 5 (by decide)
    have := hx.2
    have := hy.2
    have := total7 x
    have := total7 y
    omega
  have atK := agree k ((by decide : [(2 : Fin 7),3,4] ⊆ [2,3,4,5]) hk)
  exact voteN_true.mpr ⟨first_after tr hx small.2 (voteN_true.mp yes).1,
    g.witness hy hk ck (by omega)⟩

noncomputable def guarded (c : Row 7) (R : Nat) (V : Int) (x : Row 7) : Bool :=
  if c 4 = c 2 ∨ x 2 = 0 ∨ x 3 = 0 then label c R V x else false

theorem Exceptional.guard (g : Exceptional c R V) :
    Sufficient c R (guarded c R V) [2,3,4,5] := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨x,y,hx,hy,tr,diff⟩
  by_cases hi : i ∈ [(2 : Fin 7),3,4,5]
  · exact .inl hi
  by_cases hj : j ∈ [(2 : Fin 7),3,4,5]
  · exact .inr hj
  have agree := Batch.transfer_agree tr hi hj
  have rev : Transfer j i y x := ⟨tr.distinct.symm,tr.gain,tr.loss,
    fun l lj li => (tr.off l li lj).symm⟩
  apply False.elim
  apply diff
  unfold guarded
  rw [agree 2 (by decide),agree 3 (by decide)]
  split
  · rename_i open'
    have openx : OpenReply c x := by
      unfold OpenReply
      rw [agree 2 (by decide),agree 3 (by decide)]
      exact open'
    exact Bool.eq_iff_iff.mpr ⟨g.transport hx hy tr hi hj openx,
      g.transport hy hx rev hj hi open'⟩
  rfl

#print axioms Exceptional.guard

end Transfers.SevenTight
