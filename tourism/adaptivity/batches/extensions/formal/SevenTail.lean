import SevenReduction
namespace Transfers.SevenTight
open Gap
variable {R D B : Nat} {c x : Row 7} {V : Int} {t : Fin 7} {E W : List (Fin 7)}

theorem Ordered.tail_le (o : Ordered c) (ht : t ∉ core) : c t ≤ c 5 :=
  o.desc 5 t ((by decide : ∀ i : Fin 7, i ∉ core → 5 ≤ i) t ht)

theorem tail_exists (loss : ¬ TwoBatchAtMost c R (label c R V) 5) :
    ∃ x t, Feasible c R x ∧ label c R V x = true ∧ t ∉ core ∧ 0 < x t := by
  apply Classical.byContradiction
  intro no
  apply loss
  apply two_batch_of_sufficient (q := core)
  apply sufficient_iff_covers.mpr
  rintro i j ⟨x,y,hx,hy,tr,ne⟩
  by_cases hi : i ∈ core
  · exact Or.inl hi
  by_cases hj : j ∈ core
  · exact Or.inr hj
  have a : label c R V x ≠ true := fun yes => no ⟨x,i,hx,yes,hi,by have := tr.loss; omega⟩
  have b : label c R V y ≠ true := fun yes => no ⟨y,j,hy,yes,hj,by have := tr.gain; omega⟩
  exact False.elim (ne (Bool.eq_iff_iff.mpr ⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩))

theorem Ordered.tail_apart (o : Ordered c)
    (wide : (mass c four : Int)+c 5 < ↑R+V) (ht : t ∉ core) (te : t ∈ E)
    (hx : Feasible c R x) (ne : E.Nodup) (le : E.length = 3) (full : R ≤ (E.map x).sum)
    (nw : W.Nodup) (lw : W.length = 3) (high : V-1 < (↑(W.map (other c x)).sum : Int)) :
    ∀ i ∈ E, i ∉ W := by
  let Z := W.filter (fun a => decide (a ∉ E))
  have mem (i) : i ∈ Z ↔ i ∈ W ∧ i ∉ E := by simp [Z]
  have nz : Z.Nodup := nw.filter _
  have nd := Gates.paired ne nz (fun i hi hz => ((mem i).mp hz).2 hi)
  have sub : Z ⊆ W := fun _ hz => ((mem _).mp hz).1
  have left : E ⊆ E ++ Z := fun _ hi => List.mem_append.mpr (.inl hi)
  have right : W ⊆ E ++ Z := by
    intro i hi
    by_cases he : i ∈ E
    · exact List.mem_append.mpr (.inl he)
    exact List.mem_append.mpr (.inr ((mem _).mpr ⟨hi,he⟩))
  have a := mass_sub ne left x
  have d := mass_sub nw right (other c x)
  have e := mass_other_sum (U := E ++ Z) (c := c) (x := x) (fun i _ => hx.1 i)
  have big : 6 ≤ (E ++ Z).length := by
    apply Nat.le_of_not_gt
    intro short
    have lead := four_leading o
    have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo (nd.erase t)
      (by rw [List.length_erase_of_mem (left te),lead.len]; omega)
    have := o.tail_le ht
    unfold mass at wide
    rw [Batch.list_mass c (left te)] at e
    omega
  rw [List.length_append] at big
  intro i he hw
  exact ((mem i).mp (reverse_sub nz sub (by omega) hw)).2 he

theorem Ordered.promote (o : Ordered c) (lw : W.length = 3)
    (a b : Fin 7) (na : a ∉ W) (ab : a ≠ b) :
    ∃ k ∈ core, k ∉ W ∧ k ≠ b ∧ c a ≤ c k := by
  by_cases ha : a ∈ core
  · exact ⟨a,ha,na,ab,Nat.le_refl _⟩
  apply Classical.byContradiction
  intro no
  have sub : core ⊆ b :: W := by
    intro k hk
    by_cases eq : k = b
    · exact List.mem_cons.mpr (.inl eq)
    by_cases mem : k ∈ W
    · exact List.mem_cons.mpr (.inr mem)
    have lead := core_leading o
    exact False.elim (no ⟨k,hk,mem,eq,Nat.le_trans (lead.lo a ha) (lead.hi k hk)⟩)
  have := (by decide : core.Nodup).length_le_of_subset sub
  rw [List.length_cons,lw] at this
  exact absurd this (by decide)

theorem Ordered.wide_pair (o : Ordered c) (wide : (mass c four : Int)+c 5 < ↑R+V)
    (loss : ¬ TwoBatchAtMost c R (label c R V) 5) :
    ∃ i ∈ core, ∃ j ∈ core, i ≠ j ∧ R ≤ c i+c j+c 5 ∧ V+c i+c j ≤ (mass c core : Int) := by
  obtain ⟨x,t,hx,yes,ht,pos⟩ := tail_exists loss
  obtain ⟨⟨E,ne,le,full⟩,W,nw,lw,high⟩ := voteN_true.mp yes
  have te : t ∈ E := by
    apply Decidable.byContradiction
    intro miss
    have := outside_zero ne (by have := hx.2; omega : total x ≤ (E.map x).sum) miss
    omega
  have apart := o.tail_apart wide ht te hx ne le (by omega) nw lw high
  have small := Six.sum_mono x c E (fun i _ => hx.1 i)
  have other' := Six.sum_mono (other c x) c W (fun _ _ => Nat.sub_le _ _)
  have size : (E.erase t).length = 2 := by rw [List.length_erase_of_mem te,le]
  obtain ⟨a,b,eq⟩ : ∃ a b, E.erase t = [a,b] := by
    generalize E.erase t = L at size ⊢
    match L with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at size
  have clean := ne.erase t
  rw [eq] at clean
  have ab : a ≠ b := by simpa using clean
  obtain ⟨i,hi,ni,ib,ca⟩ := o.promote lw a b
    (apart a (List.mem_of_mem_erase (by rw [eq]; simp : a ∈ E.erase t))) ab
  obtain ⟨j,hj,nj,ji,cb⟩ := o.promote lw b i
    (apart b (List.mem_of_mem_erase (by rw [eq]; simp : b ∈ E.erase t))) ib.symm
  have lead := core_leading o
  have all : (i :: j :: W).Nodup := by simp [nw,ni,nj,ji.symm]
  have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo all
    (by rw [List.length_cons,List.length_cons,lw,lead.len]; decide)
  have := o.tail_le ht
  rw [Batch.list_mass c te,eq] at small
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at small ub
  unfold mass
  exact ⟨i,hi,j,hj,ji.symm,by omega,by omega⟩

#print axioms Ordered.wide_pair
end Transfers.SevenTight
