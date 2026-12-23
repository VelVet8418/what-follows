import SevenTail
namespace Transfers.SevenTight
variable {R D B : Nat} {c : Row 7} {V : Int}

def Marked (c : Row 7) (R : Nat) (V : Int) (i j : Fin 7) : Prop :=
  R ≤ c i+c j+c 5 ∧ V+c i+c j ≤ (mass c core : Int) ∧
    (R+V ≤ (mass c core : Int) → (mass c core : Int) ≤ V+c i+c j+1)

theorem Ordered.mark (o : Ordered c)
    (wide : (mass c four : Int)+c 5 < ↑R+V)
    (tree : AdaptiveAtMost c R (label c R V) D)
    (loss : ¬ TwoBatchAtMost c R (label c R V) (D+1)) :
    ∃ i ∈ core, ∃ j ∈ core, i ≠ j ∧ Marked c R V i j := by
  obtain rfl := only_four o tree loss
  obtain ⟨i,hi,j,hj,ne,fit,low⟩ := o.wide_pair wide loss
  refine ⟨i,hi,j,hj,ne,fit,low,?_⟩
  intro cap
  have high : 6 ≤ R := (reduction o tree loss).2.1
  have g : Hard c R V 4 := ⟨o,high,cap,tree,loss⟩
  exact (g.pair hi hj ne).resolve_right (by simp; omega)

theorem no_mark_bound (o : Ordered c)
    (wide : (mass c four : Int)+c 5 < ↑R+V)
    (none : ∀ i ∈ core, ∀ j ∈ core, i ≠ j → ¬ Marked c R V i j)
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨i,hi,j,hj,ne,mark⟩ := o.mark wide tree loss
  exact none i hi j hj ne mark

theorem no_mark_gap (o : Ordered c)
    (wide : (mass c four : Int)+c 5 < ↑R+V)
    (none : ∀ i ∈ core, ∀ j ∈ core, i ≠ j → ¬ Marked c R V i j)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (no_mark_bound o wide none tree.1)

theorem Ordered.tail_fit (o : Ordered c)
    (loss : ¬ TwoBatchAtMost c R (label c R V) 5) :
    R ≤ c 0+c 1+c 5 := by
  obtain ⟨x,t,hx,yes,ht,pos⟩ := tail_exists loss
  obtain ⟨⟨E,ne,le,full⟩,_⟩ := voteN_true.mp yes
  have te : t ∈ E := by
    apply Decidable.byContradiction
    intro miss
    have := Gap.outside_zero ne (by have := hx.2; omega : total x ≤ (E.map x).sum) miss
    omega
  have small := Six.sum_mono x c E (fun i _ => hx.1 i)
  have lead := o.leading
  have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo (ne.erase t)
    (by rw [List.length_erase_of_mem te,le,lead.len]; decide)
  have := o.tail_le ht
  rw [Batch.list_mass c te] at small
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ub
  omega

theorem tail_gap (o : Ordered c) (large : c 0+c 1+c 5 < R)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 := by
  apply batch.2
  apply Classical.byContradiction
  intro loss
  obtain rfl := only_four o tree.1 loss
  exact Nat.not_le_of_gt large (o.tail_fit loss)

#print axioms no_mark_gap
#print axioms tail_gap
end Transfers.SevenTight
