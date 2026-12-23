import SevenSmallTable
import SevenPeakRows

/-!
# Realize the finite adversary for totals four and five
-/
namespace Transfers.SevenSmall
open SevenTight
variable {R : Nat} {c x : Row 7} {V : Int} {p : Probe}

theorem find (small : R ∈ [4,5]) (a b k l : Col) :
    ∃ p : Probe, fits R p = true ∧ atRow R p a = 0 ∧ atRow R p b = 0 ∧
      atRow R p k = third R a b k ∧
      (∃ i, i ∉ [a,b,k,l] ∧ atRow R p i = 2) ∧
      (∃ q, q ∉ [a,b,k,l] ∧ atRow R p q = 0) := by
  have all := all_tests R small a
  have mem : ∀ i : Col, i ∈ cols := by decide
  unfold test at all
  simp only [List.all_eq_true,List.any_eq_true,List.mem_filter,beq_iff_eq] at all
  obtain ⟨p,⟨⟨⟨hp,ha⟩,hb⟩,hk⟩,wins'⟩ := all b (mem _) k (mem _) l (mem _)
  unfold catalog at hp
  have fit := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hp).2).1
  simp only [wins,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at wins'
  obtain ⟨⟨i,_,hi,bi⟩,q,_,hq,bq⟩ := wins'
  exact ⟨p,fit,ha,hb,hk,⟨i,hi,bi⟩,q,hq,bq⟩

theorem valid (o : Ordered c) (room : 2 ≤ c 5)
    (small : R ∈ [4,5]) (wide : V+2 ≤ (mass c top : Int)) (fit : fits R p = true) :
    SevenTight.Pass c R V (atRow R p) [p.1,p.2.1,p.2.2] := by
  simp only [fits,decide_eq_true_eq] at fit
  simp at small
  obtain ⟨nd,last,loss⟩ := fit
  have off (l) (hl : l ∉ [p.1,p.2.1,p.2.2]) : atRow R p l = 0 := by
    simp at hl
    simp [atRow,hl]
  have on (l) (hl : l ∈ [p.1,p.2.1,p.2.2]) : 0 < atRow R p l := by
    unfold atRow
    simp at hl
    rcases hl with rfl|rfl|rfl <;> simp <;> repeat' first | split | omega
  have sum : ([p.1,p.2.1,p.2.2].map (atRow R p)).sum = R := by
    have h := nd
    simp at h
    simp [atRow,Ne.symm h.1.1,Ne.symm h.1.2,Ne.symm h.2]
    omega
  have hx : Feasible c R (atRow R p) := by
    refine ⟨?_,(Batch.total_supported nd off).trans sum⟩
    intro l
    by_cases e : l = 6
    · rw [e]
      exact Nat.le_trans last (o.pos 6)
    have := o.desc l 5 (by omega)
    unfold atRow
    repeat' first | split | omega
  have balance := mass_other_sum (U := top) (x := atRow R p) (c := c) (fun i _ => hx.1 i)
  have upper : (top.map (atRow R p)).sum ≤ 2 := by
    simp only [top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  unfold mass at wide
  exact ⟨hx,voteN_true.mpr ⟨⟨_,nd,rfl,by omega⟩,top,by decide,rfl,by omega⟩,nd,rfl,on,off⟩

def ask : Tree 7 → Col
  | .leaf _ => 0
  | .ask k _ => k

def follow : Tree 7 → Nat → Tree 7
  | .leaf b, _ => .leaf b
  | .ask _ f, a => f a

theorem step (t : Tree 7) (x : Row 7) (a : Nat) (reply : x (ask t) = a) (d : Nat)
    (bound : (t.path x).length ≤ d + 1) :
    ((follow t a).path x).length ≤ d ∧ t.path x ⊆ ask t :: (follow t a).path x := by
  cases t with
  | leaf => simp [Tree.path,follow]
  | ask k f =>
    change x k = a at reply
    simp only [Tree.path,List.length_cons,reply] at bound ⊢
    exact ⟨by simpa [follow] using bound,fun _ h => h⟩

theorem exclude (o : Ordered c) (room : 2 ≤ c 5)
    (small : R ∈ [4,5]) (wide : V+2 ≤ (mass c top : Int))
    (tree : AdaptiveAtMost c R (label c R V) 4) : False := by
  obtain ⟨t,sol,dep⟩ := tree
  let a := ask t
  let s := follow t 0
  let b := ask s
  let u := follow s 0
  let k := ask u
  let v := follow u (third R a b k)
  let l := ask v
  obtain ⟨p,fit,ha,hb,hk,⟨i,hi,bi⟩,q,hq,bq⟩ := find small a b k l
  have ok := valid o room small wide fit
  obtain ⟨d1,m1⟩ := step t _ 0 ha 3 (dep _ ok.feasible)
  obtain ⟨d2,m2⟩ := step s _ 0 hb 2 d1
  obtain ⟨d3,m3⟩ := step u _ _ hk 1 d2
  obtain ⟨d4,m4⟩ := step v (atRow R p) _ rfl 0 d3
  have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero d4)
  rw [empty] at m4
  have sub : t.path (atRow R p) ⊆ [a,b,k,l] :=
    List.Subset.trans m1 (List.cons_subset_cons a (List.Subset.trans m2
      (List.cons_subset_cons b (List.Subset.trans m3 (List.cons_subset_cons k m4)))))
  have occupied : i ∈ [p.1,p.2.1,p.2.2] := by
    apply Decidable.byContradiction
    intro e
    have := ok.off _ e
    omega
  have hole : q ∉ [p.1,p.2.1,p.2.2] := by
    intro e
    have := ok.on _ e
    omega
  exact hi (sub (ok.force o.pos sol occupied (by omega) hole (fun h => hq (sub h))))

#print axioms exclude

end Transfers.SevenSmall
