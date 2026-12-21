import MassTools
import Top

/-!
# The eleven possible supports in a synthetic nine-column example

Two triples must carry at least 11 and 12 respectively. They cannot
share a position because the five largest capacities have sum only 22.
The finite calculation uses triples of positions, not all feasible rows.
-/
namespace Transfers.Nine

abbrev Cell := Fin 9
abbrev Block := List Cell

def cap : Row 9 := fun i => [6,5,5,3,3,2,2,1,1][i.val]'i.isLt
def OK (x : Row 9) := Feasible cap 11 x
noncomputable def result := voteN cap 3 3 10 11

/-- The only triples on which 11 units can sit while another triple carries 12. -/
def supports : List Block :=
  [[1,2,5], [1,2,6], [1,2,7], [1,2,8],
   [1,3,4], [2,3,4], [0,3,4],
   [0,3,5], [0,3,6], [0,4,5], [0,4,6]]

def Good (x : Row 9) : Prop := ∃ I ∈ supports, 11 ≤ (I.map x).sum

def choose (k : Nat) : Block → List Block
  | [] => if k = 0 then [[]] else []
  | i :: t => choose k t ++
    (if k = 0 then [] else (choose (k-1) t).map (i :: ·))

theorem chosen {u w : Block} (sub : u.Sublist w) :
    u ∈ choose u.length w := by
  induction sub with
  | slnil => simp [choose]
  | cons a _ ih => rw [choose]; exact List.mem_append_left _ ih
  | cons_cons a _ ih =>
    rw [choose,List.length_cons,ite_eq_right (by omega)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

private def pool (n : Nat) : List Block :=
  (choose 3 (List.finRange 9)).filter fun t => decide (n ≤ (t.map cap).sum)

private theorem normal {x : Row 9} {n : Nat} {U : Block}
    (nd : U.Nodup) (len : U.length = 3)
    (bound : ∀ i, x i ≤ cap i) (enough : n ≤ (U.map x).sum) :
    ∃ V ∈ pool n, V.Nodup ∧ n ≤ (V.map x).sum := by
  let V := (List.finRange 9).filter fun i => decide (i ∈ U)
  have sub : V.Sublist (List.finRange 9) := List.filter_sublist
  have nv := sub.nodup (List.nodup_finRange _)
  have perm : V.Perm U := by
    rw [List.perm_ext_iff_of_nodup nv nd]
    intro i
    simp [V]
  have length : V.length = 3 := perm.length_eq.trans len
  have large : n ≤ (V.map x).sum := by rwa [(perm.map x).sum_nat]
  refine ⟨V, List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,nv,large⟩
  · exact length ▸ chosen sub
  · exact Nat.le_trans large (mass_sum_le (fun i _ => bound i))

private theorem sum_subset {x : Row 9} {I J : Block}
    (ni : I.Nodup) (nj : J.Nodup) (sub : I ⊆ J) :
    (I.map x).sum ≤ (J.map x).sum := by
  let p := fun i => decide (i ∈ I)
  have eq : (J.filter p).Perm I := by
    rw [List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nj) ni]
    intro i
    simp only [List.mem_filter, p,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have split := ((List.filter_append_perm p J).map x).sum_nat
  rw [List.map_append,List.sum_append,(eq.map x).sum_nat] at split
  omega

private theorem bound_pair {x : Row 9} {I J : Block} (ok : OK x) (ni : I.Nodup) (nj : J.Nodup)
    (a : 11 ≤ (I.map x).sum) (b : 12 ≤ (J.map (other cap x)).sum) :
    23 ≤ (I.map cap).sum + ((J.filter fun i => decide (i ∉ I)).map cap).sum := by
  -- Put the overlap into I and count each available room just once.
  let p := fun i => decide (i ∈ I)
  have overlap : J.filter p ⊆ I :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have le := sum_subset (x := other cap x) (List.filter_sublist.nodup nj)
    ni overlap
  have fit := mass_other_sum (U := I) (c := cap) (x := x) (fun i _ => ok.1 i)
  have split := ((List.filter_append_perm p J).map (other cap x)).sum_nat
  rw [List.map_append,List.sum_append] at split
  have rest : ((J.filter fun i => !p i).map (other cap x)).sum ≤
      ((J.filter fun i => !p i).map cap).sum :=
    mass_sum_le (fun i _ => Nat.sub_le _ _)
  have pred : (fun i => decide (i ∉ I)) = (fun i => !p i) := by
    funext i
    simp [p]
  rw [pred]
  omega

private theorem reduced :
    ∀ I ∈ pool 11, ∀ J ∈ pool 12,
    23 ≤ (I.map cap).sum + ((J.filter fun i => decide (i ∉ I)).map cap).sum →
    I ∈ supports := by
  decide +kernel

private theorem witnesses :
    ∀ I ∈ supports, ∃ J ∈ pool 12, (I ++ J).Nodup ∧ I.length = 3 ∧
      J.length = 3 ∧ 12 ≤ (J.map cap).sum := by
  decide +kernel

theorem classify {x : Row 9} (ok : OK x) : result x = true ↔ Good x := by
  rw [result,voteN_true]
  constructor
  · rintro ⟨⟨U,nu,lu,hu⟩,⟨V,nv,lv,hv⟩⟩
    obtain ⟨I,hi,ni,a⟩ := normal (x := x) (n := 11) nu lu ok.1 (by omega)
    obtain ⟨J,hj,nj,b⟩ := normal (x := other cap x) (n := 12) nv lv
      (fun _ => Nat.sub_le _ _) (by omega)
    exact ⟨I,reduced I hi J hj (bound_pair ok ni nj a b),a⟩
  · rintro ⟨I,hi,a⟩
    obtain ⟨J,_,nd,li,lj,large⟩ := witnesses I hi
    have le := sum_subset (x := x) nd (List.nodup_finRange 9)
      (fun i _ => List.mem_finRange i)
    rw [List.map_append,List.sum_append,show ((List.finRange 9).map x).sum = 11 from ok.2] at le
    have fit := mass_other_sum (U := J) (c := cap) (x := x) (fun i _ => ok.1 i)
    have split := List.nodup_append.mp nd
    exact ⟨⟨I,split.1,li,by omega⟩,⟨J,split.2.1,lj,by omega⟩⟩

#print axioms classify

end Transfers.Nine
