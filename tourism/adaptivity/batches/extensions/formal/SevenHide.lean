import SevenPeakRows

/-!
# Hide all positions required by every second witness

When the second peak is at most one below maximum, these positions
together carry at most one unit on a pass.
-/
namespace Transfers.SevenTight

variable {R d : Nat} {c x y : Row 7} {V : Int} {i j : Fin 7}
variable {Q W : List (Fin 7)}

theorem top_leading (o : Ordered c) : Capacity.Leading c 3 (c 2) top := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro k hk
    exact o.desc k 2 ((by decide : ∀ k : Fin 7, k ∈ top → k ≤ 2) k hk)
  intro k hk
  exact o.desc 2 k ((by decide : ∀ k : Fin 7, k ∉ top → 2 ≤ k) k hk)

theorem four_leading (o : Ordered c) : Capacity.Leading c 4 (c 3) four := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro k hk
    exact o.desc k 3 ((by decide : ∀ k : Fin 7, k ∈ four → k ≤ 3) k hk)
  intro k hk
  exact o.desc 3 k ((by decide : ∀ k : Fin 7, k ∉ four → 3 ≤ k) k hk)

theorem Ordered.required (o : Ordered c) (nd : W.Nodup) (len : W.length = 3)
    (ok : V ≤ (mass c W : Int)) (need : (mass c four : Int) - c i < V) : i ∈ W := by
  apply Decidable.byContradiction
  intro miss
  have lead := four_leading o
  have le := OrderedGap.top_bound lead.nd lead.hi lead.lo
    (List.nodup_cons.mpr ⟨miss,nd⟩) (by rw [List.length_cons,len,lead.len]; decide)
  rw [List.map_cons,List.sum_cons] at le
  unfold mass at ok need
  omega

theorem Ordered.allowance (o : Ordered c) (near : (mass c top : Int) ≤ V+1)
    (hx : Feasible c R x) (nd : W.Nodup) (len : W.length = 3)
    (high : V-1 < (mass (other c x) W : Int)) :
    V ≤ (mass c W : Int) ∧ mass x W ≤ 1 := by
  have lead := top_leading o
  have le := OrderedGap.top_bound lead.nd lead.hi lead.lo nd (by rw [len,lead.len]; decide)
  have balance := mass_other_sum (U := W) (x := x) (c := c) (fun l _ => hx.1 l)
  unfold mass at *
  omega

theorem transfer_mass (tr : Transfer i j x y) (nd : W.Nodup)
    (hi : i ∈ W) (hj : j ∈ W) : mass x W = mass y W := by
  have h := nd.mem_erase_iff.mpr (And.intro tr.distinct.symm hj)
  have same : ((W.erase i |>.erase j).map x) = ((W.erase i |>.erase j).map y) := by
    apply List.map_congr_left
    intro k hk
    obtain ⟨kj,hm⟩ := (nd.erase i).mem_erase_iff.mp hk
    exact tr.off k (nd.mem_erase_iff.mp hm).1 kj
  unfold mass
  rw [Batch.list_mass x hi,Batch.list_mass y hi,Batch.list_mass x h,
    Batch.list_mass y h,same,tr.loss,tr.gain]
  omega

theorem first_after (tr : Transfer i j x y) (hx : Feasible c R x)
    (one : x i ≤ 1) (peak : AboveN x 3 (↑R-1)) : AboveN y 3 (↑R-1) := by
  obtain ⟨L,nd,len,high⟩ := peak
  have hi : i ∈ L := by
    apply Decidable.byContradiction
    intro miss
    have := Gap.outside_zero nd (by have := hx.2; omega : total x ≤ (L.map x).sum) miss
    have := tr.loss
    omega
  by_cases hj : j ∈ L
  · have eq := transfer_mass tr nd hi hj
    unfold mass at eq
    exact ⟨L,nd,len,by omega⟩
  have absent : j ∉ L.erase i := fun h => hj (nd.mem_erase_iff.mp h).2
  refine ⟨j :: L.erase i,List.nodup_cons.mpr ⟨absent,nd.erase i⟩,?_,?_⟩
  · rw [List.length_cons,List.length_erase_of_mem hi,len]
  have same := List.map_congr_left (Batch.transfer_agree tr nd.not_mem_erase absent)
  rw [Batch.list_mass x hi,same] at high
  rw [List.map_cons,List.sum_cons,tr.gain]
  omega

theorem Ordered.retain (o : Ordered c) (near : (mass c top : Int) ≤ V+1)
    (ni : (mass c four : Int) - c i < V) (nj : (mass c four : Int) - c j < V)
    (hx : Feasible c R x) (hy : Feasible c R y) (tr : Transfer i j x y)
    (yes : label c R V x = true) : label c R V y = true := by
  obtain ⟨first,W,nd,len,high⟩ := voteN_true.mp yes
  obtain ⟨ok,allow⟩ := o.allowance near hx nd len high
  have hi := o.required nd len ok ni
  have hj := o.required nd len ok nj
  have eq := transfer_mass tr nd hi hj
  have one : x i ≤ 1 := by unfold mass at allow; rw [Batch.list_mass x hi] at allow; omega
  refine voteN_true.mpr ⟨first_after tr hx one first,W,nd,len,?_⟩
  have := mass_other_sum (U := W) (x := x) (c := c) (fun l _ => hx.1 l)
  have := mass_other_sum (U := W) (x := y) (c := c) (fun l _ => hy.1 l)
  unfold mass at eq
  omega

theorem Ordered.hide (o : Ordered c) (near : (mass c top : Int) ≤ V+1)
    (necessary : ∀ i, i ∉ Q → (mass c four : Int) - c i < V) :
    Sufficient c R (label c R V) Q := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨x,y,hx,hy,tr,diff⟩
  by_cases hi : i ∈ Q
  · exact .inl hi
  by_cases hj : j ∈ Q
  · exact .inr hj
  have rev : Transfer j i y x := ⟨tr.distinct.symm,tr.gain,tr.loss,
    fun k kj ki => (tr.off k ki kj).symm⟩
  exact False.elim (diff (Bool.eq_iff_iff.mpr
    ⟨o.retain near (necessary i hi) (necessary j hj) hx hy tr,
     o.retain near (necessary j hj) (necessary i hi) hy hx rev⟩))

theorem Hard.peak_three (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1) : d = 3 := by
  rcases g.depth with h|h
  · exact h
  have need := g.mandatory_two near
  have works : Sufficient c R (label c R V) [2,3,4,5,6] := by
    apply g.toOrdered.hide near
    intro i hi
    have := g.desc i 1 ((by decide : ∀ i : Fin 7, i ∉ [2,3,4,5,6] → i ≤ 1) i hi)
    omega
  exact False.elim (g.loss ((two_batch_of_sufficient works).mono (by rw [h]; decide)))

theorem Hard.peak_five (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1) :
    V ≤ (mass c four : Int) - c 2 ∧ c 5 = 1 := by
  have pair : V ≤ (mass c four : Int) - c 2 := by
    apply Int.le_of_not_gt
    intro need
    have works : Sufficient c R (label c R V) [3,4,5,6] := by
      apply g.toOrdered.hide near
      intro i hi
      have := g.desc i 2 ((by decide : ∀ i : Fin 7, i ∉ [3,4,5,6] → i ≤ 2) i hi)
      omega
    exact g.loss ((two_batch_of_sufficient works).mono (by rw [g.peak_three near]; decide))
  refine ⟨pair,?_⟩
  apply Decidable.byContradiction
  intro ne
  have eq := g.peak_three near
  subst d
  have enough (i) (hi : i ∈ [(2 : Fin 7),3]) : V ≤ (mass c four : Int) - c i := by
    have := g.desc 2 i ((by decide : ∀ i : Fin 7, i ∈ [2,3] → 2 ≤ i) i hi)
    omega
  have := g.pos 5
  obtain ⟨X,b,same,rows⟩ := g.probes near [2,3] (by decide) enough
    (k := 5) (.inl rfl) (w := 2) (by omega)
  obtain ⟨t,sol,dep⟩ := g.tree
  have sh : Shallow c R V t := ⟨g.pos,sol,dep⟩
  obtain ⟨p,bi,b4,b5⟩ := rows 2 (by decide)
  obtain ⟨q,cj,c4,c5⟩ := rows 3 (by decide)
  have eq := sh.intersection p q (by
    intro l h
    simp at h
    rcases h with rfl|rfl|rfl <;> omega) (by
    intro l h
    simp at h
    rcases h with rfl|rfl|rfl <;> omega) (by
    intro k hk hl
    have ki : k ≠ 2 := fun e => (by decide : (2 : Fin 7) ∉ [3,4,5]) (e ▸ hl)
    have kj : k ≠ 3 := fun e => (by decide : (3 : Fin 7) ∉ [2,4,5]) (e ▸ hk)
    rw [same 2 (by decide) k ki,same 3 (by decide) k kj])
  have := q.off 2 (by decide)
  have := congrFun eq 2
  omega

#print axioms Hard.peak_three
#print axioms Hard.peak_five

end Transfers.SevenTight
