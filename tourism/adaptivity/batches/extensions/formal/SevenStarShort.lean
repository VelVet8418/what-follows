import SevenIntervals
namespace Transfers.SevenTight
open SevenSmall
variable {R δ z : Nat} {c x y : Row 7} {V : Int} {i j : Col} {W : List Col}

theorem Star.with_zero (g : Star c R V δ) (hx : Feasible c R x)
    (nd : W.Nodup) (len : W.length = 3) (high : V-1 < (mass (other c x) W : Int))
    (mem : (0 : Col) ∈ W) : x 0+c 3+δ ≤ R := by
  have lead := top_leading g.toOrdered
  have sub := OrderedGap.top_bound lead.nd lead.hi lead.lo nd (by rw [len,lead.len]; decide)
  have bal := mass_other_sum (U:=W) (c:=c) (x:=x) (fun i _ => hx.1 i)
  rw [Batch.list_mass x mem] at bal
  have h := g.joint
  simp only [mass,four,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h high sub
  omega

theorem Star.without (g : Star c R V δ) (hx : Feasible c R x)
    (nd : W.Nodup) (len : W.length = 3) (high : V-1 < (mass (other c x) W : Int))
    (miss : (0 : Col) ∉ W) : (1 : Col) ∈ W ∧ (2 : Col) ∈ W ∧ mass x W ≤ 1 := by
  have v := g.joint
  have sh := g.short
  have bal := mass_other_sum (U:=W) (c:=c) (x:=x) (fun i _ => hx.1 i)
  have full := List.nodup_cons.mpr ⟨miss,nd⟩
  have lead := four_leading g.toOrdered
  have sub := OrderedGap.top_bound lead.nd lead.hi lead.lo full
    (by rw [List.length_cons,len,lead.len]; decide)
  rw [List.map_cons,List.sum_cons] at sub
  unfold mass at high v
  have needed (i : Col) (ne : i ≠ 0) (big : c 4+2 ≤ c i) : i ∈ W := by
    apply Decidable.byContradiction
    intro out
    have core' := core_leading g.toOrdered
    have ub := OrderedGap.top_bound core'.nd core'.hi core'.lo
      (List.nodup_cons.mpr ⟨(by simp [ne,out] : i ∉ 0 :: W),full⟩)
      (by rw [List.length_cons,List.length_cons,len,core'.len]; decide)
    have plus : (core.map c).sum = (four.map c).sum + c 4 := by
      simp only [core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons] at ub
    omega
  have := g.strict
  exact ⟨needed 1 (by decide) (by omega),needed 2 (by decide) (by omega),by unfold mass; omega⟩

theorem Star.short_move (g : Star c R V δ) (hx : Feasible c R x) (hy : Feasible c R y)
    (tr : Transfer i j x y) (hi : i ∈ [(1 : Col),2]) (hj : j ∈ [(1 : Col),2])
    (small : R ≤ x 0+c 4+c 5) (yes : label c R V x = true) :
    label c R V y = true := by
  obtain ⟨first,W,nd,len,high⟩ := voteN_true.mp yes
  have miss : (0 : Col) ∉ W := fun h => by
    have := g.with_zero hx nd len high h
    have := g.broad
    omega
  obtain ⟨a,b,low⟩ := g.without hx nd len high miss
  have sub : [(1 : Col),2] ⊆ W := by simp [a,b]
  have mi := sub hi
  have mj := sub hj
  have eq := transfer_mass tr nd mi mj
  have one : x i ≤ 1 := by unfold mass at low; rw [Batch.list_mass x mi] at low; omega
  refine voteN_true.mpr ⟨first_after tr hx one first,W,nd,len,?_⟩
  have := mass_other_sum (U := W) (x := x) (c := c) (fun l _ => hx.1 l)
  have := mass_other_sum (U := W) (x := y) (c := c) (fun l _ => hy.1 l)
  unfold mass at eq
  omega

theorem Star.short_fixed (g : Star c R V δ) (hx : Feasible c R x) (hy : Feasible c R y)
    (short : R ≤ x 0+c 4+c 5) (same : Agree [0,3,4,5,6] x y) :
    label c R V x = label c R V y := by
  let F (u : Row 7) := if R ≤ u 0+c 4+c 5 then label c R V u else false
  have fixed : Sufficient c R F [0,3,4,5,6] := by
    apply sufficient_iff_covers.mpr
    rintro i j ⟨u,v,hu,hv,tr,diff⟩
    by_cases hi : i ∈ [(0 : Col),3,4,5,6]
    · exact .inl hi
    by_cases hj : j ∈ [(0 : Col),3,4,5,6]
    · exact .inr hj
    have mem := (by decide : ∀ i : Col, i ∉ [0,3,4,5,6] → i ∈ [1,2])
    have rev : Transfer j i v u := ⟨tr.distinct.symm,tr.gain,tr.loss,
      fun k a b => (tr.off k b a).symm⟩
    have eq := Batch.transfer_agree tr hi hj 0 (by decide)
    apply False.elim
    apply diff
    unfold F
    rw [eq]
    split
    next h => apply Bool.eq_iff_iff.mpr; exact ⟨g.short_move hu hv tr (mem i hi) (mem j hj) (by omega), g.short_move hv hu rev (mem j hj) (mem i hi) h⟩
    rfl
  have eq := fixed x y hx hy same
  unfold F at eq
  rw [← same 0 (by decide),ite_eq_left short,ite_eq_left short] at eq
  exact eq

#print axioms Star.short_fixed
end Transfers.SevenTight
