import SevenSmallFour
import SevenNearTable
import SevenHide

namespace Transfers.SevenSmall
open SevenTight

variable {R : Nat} {c : Row 7} {V : Int} {p : Probe}

theorem near_valid (o : Ordered c) (room : 2 ≤ c 5)
    (small : R ∈ [4,5]) (low : V ≤ (mass c four : Int) - c 1)
    (fit : fits R p = true) (ok : allowed R p = true) :
    SevenTight.Pass c R V (atRow R p) [p.1,p.2.1,p.2.2] := by
  have old := valid (V := ↑(mass c top)-2) o room small (by omega) fit
  have x := old.feasible
  refine ⟨x,voteN_true.mpr ⟨(voteN_true.mp old.yes).1,?_⟩,old.nd,old.len,old.on,old.off⟩
  simp only [allowed,List.any_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨i,hi,zero⟩ := ok
  have member : i ∈ four := (by decide : [(1 : Col),2,3] ⊆ four) hi
  have smaller := o.desc 1 i ((by decide : ∀ i : Col, i ∈ [1,2,3] → 1 ≤ i) i hi)
  have eq : (four.erase i).map (other c (atRow R p)) = (four.erase i).map c :=
    List.map_congr_left fun k hk => by simp [other,zero k hk]
  refine ⟨four.erase i,(four_leading o).nd.erase i,
    by rw [List.length_erase_of_mem member]; rfl,?_⟩
  rw [eq]
  unfold mass at low
  rw [Batch.list_mass c member] at low
  omega

theorem near_exclude (o : Ordered c) (room : 2 ≤ c 5)
    (small : R ∈ [4,5]) (low : V ≤ (mass c four : Int) - c 1)
    (tree : AdaptiveAtMost c R (label c R V) 4) : False := by
  obtain ⟨t,sol,dep⟩ := tree
  let a := ask t
  have all := near_tests R small a
  have mem : ∀ i : Col, i ∈ cols := by decide
  simp only [nearTest,List.all_eq_true,List.any_eq_true,List.mem_filter,beq_iff_eq] at all
  obtain ⟨v,_,first⟩ := all
  let s := follow t v
  let b := ask s
  obtain ⟨w,_,second⟩ := first b (mem _)
  let u := follow s w
  let k := ask u
  obtain ⟨z,_,third'⟩ := second k (mem _)
  let f := follow u z
  let l := ask f
  obtain ⟨p,⟨⟨⟨⟨hp,ok⟩,ha⟩,hb⟩,hk⟩,win⟩ := third' l (mem _)
  unfold catalog at hp
  have fit := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hp).2).1
  have good := near_valid o room small low fit ok
  simp only [wins,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at win
  obtain ⟨⟨i,_,hi,bi⟩,q,_,hq,bq⟩ := win
  obtain ⟨d1,m1⟩ := step t _ v ha 3 (dep _ good.feasible)
  obtain ⟨d2,m2⟩ := step s _ w hb 2 d1
  obtain ⟨d3,m3⟩ := step u _ z hk 1 d2
  obtain ⟨d4,m4⟩ := step f (atRow R p) _ rfl 0 d3
  have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero d4)
  rw [empty] at m4
  have sub : t.path (atRow R p) ⊆ [a,b,k,l] :=
    List.Subset.trans m1 (List.cons_subset_cons a (List.Subset.trans m2
      (List.cons_subset_cons b (List.Subset.trans m3 (List.cons_subset_cons k m4)))))
  have occupied : i ∈ [p.1,p.2.1,p.2.2] := by
    apply Decidable.byContradiction
    intro e
    have := good.off _ e
    omega
  have hole : q ∉ [p.1,p.2.1,p.2.2] := by
    intro e
    have := good.on _ e
    omega
  exact hi (sub (good.force o.pos sol occupied (by omega) hole (fun h => hq (sub h))))

theorem small_four (o : Ordered c) (small : R ∈ [4,5])
    (tree : AdaptiveAtMost c R (label c R V) 4) :
    TwoBatchAtMost c R (label c R V) 5 := by
  by_cases room : 2 ≤ c 5
  · by_cases wide : V+2 ≤ (mass c top : Int)
    · exact False.elim (exclude o room small wide tree)
    by_cases low : V ≤ (mass c four : Int) - c 1
    · exact False.elim (near_exclude o room small low tree)
    have fixed : Sufficient c R (label c R V) [2,3,4,5,6] := by
      apply o.hide (by omega)
      intro i hi
      have := o.desc i 1 ((by decide : ∀ i : Fin 7, i ∉ [2,3,4,5,6] → i ≤ 1) i hi)
      omega
    exact two_batch_of_sufficient fixed
  have fixed : Sufficient c R (label c R V) core := by
    apply DisjointSupport.hide_units
    intro i hi
    have := o.desc 5 i ((by decide : ∀ i : Fin 7, i ∉ core → 5 ≤ i) i hi)
    have := o.pos i
    omega
  exact two_batch_of_sufficient fixed

#print axioms small_four

end Transfers.SevenSmall
