import HigherSaturated

/-!
# A fixed list of d columns in the short equality case
-/

namespace Transfers.Higher.Critical

open Transfers.Dimension

variable {m : Nat} {c z x : Row m} {R h k d : Nat} {u v : Int}
  {O Y T : List (Fin m)} {w a : Fin m}

variable (p : Critical c z R h k d u v O Y w)
include p

theorem erase_bound (a) (ao : a ∈ O) : ((O.erase a).map c).sum + 3 ≤ R := by
  apply Nat.le_of_not_gt
  intro wide
  let A := O.erase a
  have nd : A.Nodup := p.nd.erase a
  have len : A.length+1=d := (List.perm_cons_erase ao).length_eq.symm.trans p.ol
  obtain ⟨j,jo,jy⟩ := p.tail
  have aj : a ≠ j := fun e => jo (e ▸ ao)
  have aa : a ∉ A := p.nd.not_mem_erase
  have ja : j ∉ A := fun e => jo (List.mem_of_mem_erase e)
  have enough := p.enough
  have lower : (A.map fun _ => 1).sum ≤ R-2 := by
    rw [List.map_const',List.sum_replicate_nat]
    omega
  have upper : R-2 ≤ (A.map c).sum := by unfold A; omega
  obtain ⟨x,sum,limits,off⟩ := allocate_bounded nd (fun _ => 1) (fun _ => 1) c
    (R-2) (fun i _ => p.pos i) lower upper
  have req (b) (ba : b ∉ A) (by' : b ∉ Y) :
      Requires c R (voteN c h k u v) d (b :: A) (singleRule Y (b :: A) x) := by
    apply p.requires_positive (List.nodup_cons.mpr ⟨ba,nd⟩) len
    · intro i hi
      rcases List.mem_cons.mp hi with e | ia
      · exact e ▸ by'
      exact p.sep _ (List.mem_of_mem_erase ia)
    · intro i hi
      rcases List.mem_cons.mp hi with e | ia
      · rw [e,off b ba]
        exact ⟨Nat.le_refl _,p.pos b⟩
      exact limits i ia
    rw [List.map_cons,List.sum_cons,off b ba,sum]
    omega
  apply duel p.ok nd len aa ja aj _ (req a aa (p.sep _ ao)) (req j ja jy)
  intro P i ma mj
  have ia : i ≠ a := fun e => ma (by simp [e])
  have ij : i ≠ j := fun e => mj (by simp [e])
  simp [singleRule,ia,ij]

theorem outside_one (hx : Feasible c R x) (pass : AboveN (other c x) k v)
    (i) (io : i ∉ O) : x i ≤ 1 := by
  by_cases iy : i ∈ Y
  · have sum := (p.second_iff hx).mp pass
    rw [cut_sum iy x] at sum
    omega
  exact Nat.le_trans (hx.1 i) (Nat.le_of_eq (p.unit i io iy))

/-- If the first witness missed a member of O, the other d-1
capacities and two additional units could not reach the total. -/
theorem contains_core (hx : Feasible c R x) (pass : AboveN (other c x) k v)
    (nt : T.Nodup) (len : T.length=h) (above : u < (↑(T.map x).sum : Int)) :
    O ⊆ T := by
  intro a ao
  apply Decidable.byContradiction
  intro at'
  let A := O.erase a
  let f : Row m := fun i => if i ∈ A then c i else 1
  have same (i) (ia : i ∈ A) : f i = c i := by simp [f,ia]
  have empty (i) (io : i ∉ O) : f i = 1 := by
    have ia : i ∉ A := fun h => io (List.mem_of_mem_erase h)
    simp [f,ia]
  have upper (i) (it : i ∈ T) : x i ≤ f i := by
    by_cases io : i ∈ O
    · have ne : i ≠ a := fun e => at' (e ▸ it)
      rw [same i ((List.mem_erase_of_ne ne).mpr io)]
      exact hx.1 i
    rw [empty i io]
    exact p.outside_one hx pass i io
  obtain ⟨j,jo,jy⟩ := p.tail
  have wa : w ∉ A := fun e => p.wo (List.mem_of_mem_erase e)
  have ja : j ∉ A := fun e => jo (List.mem_of_mem_erase e)
  have jw : j ≠ w := fun e => jy (e.symm ▸ p.wy)
  have nd : (j :: w :: A).Nodup := by
    have na : A.Nodup := p.nd.erase a
    simp [jw,wa,ja,na]
  have low (i) (_ : i ∈ j :: w :: A) : 1 ≤ f i := by
    unfold f
    split
    · exact p.pos i
    exact Nat.le_refl _
  have high (i) (e : i ∉ j :: w :: A) : f i ≤ 1 := by
    have ia : i ∉ A := fun h => e (by simp [h])
    simp [f,ia]
  have size : T.length = (j :: w :: A).length := by
    have l : A.length+1=d := (List.perm_cons_erase ao).length_eq.symm.trans p.ol
    rw [List.length_cons,List.length_cons,len,p.rank,l]
  have bound := top_sum_le nd low high nt size
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    empty j jo,empty w p.wo,List.map_congr_left same] at bound
  have := mass_sum_le upper
  have := p.first
  have limit : (A.map c).sum+3 ≤ R := p.erase_bound a ao
  omega

theorem decision (hx : Feasible c R x) :
    PassN c h k u v x ↔ R ≤ (O.map x).sum+1 := by
  have cap := p.first
  constructor
  · rintro ⟨⟨T,nt,len,gt⟩,right⟩
    have pm := partition_by p.nd nt (p.contains_core hx right nt len gt)
    have l := pm.length_eq
    rw [List.length_append,p.ol,len,p.rank] at l
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp
      (show (free T O).length = 1 by omega)
    have ao := (mem_free.mp (show a ∈ free T O by simp [eq])).2
    have := p.outside_one hx right a ao
    rw [← (pm.map x).sum_nat,List.map_append,List.sum_append,eq,
      List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at gt
    omega
  intro large
  let B := free (List.finRange m) O
  have nd : B.Nodup := free_nd (List.nodup_finRange m)
  have sum : (O.map x).sum + (B.map x).sum = R :=
    (on_full p.nd x).symm.trans hx.2
  have sub : Y ⊆ B := fun {i} iy => mem_free.mpr
    ⟨List.mem_finRange i,fun e => p.sep i e iy⟩
  have le := inside_sum p.yd nd sub x
  refine ⟨?_,(p.second_iff hx).mpr (by omega)⟩
  by_cases big : R ≤ (O.map x).sum
  · exact above_short p.nd (by rw [p.ol]; exact Nat.le_of_lt p.short)
      (by have := nodup_size p.yd; have := p.yl; have := p.ranks; omega)
      (by omega)
  obtain ⟨a,ab,pos⟩ : ∃ a ∈ B, 0 < x a := by
    apply Classical.byContradiction
    intro none
    have zero (a) (ab : a ∈ B) : x a = 0 :=
      Nat.eq_zero_of_not_pos fun h => none ⟨a,ab,h⟩
    rw [List.map_congr_left (g := fun _ => 0) zero,List.map_const',List.sum_replicate_nat,
      Nat.mul_zero] at sum
    omega
  exact ⟨a :: O,List.nodup_cons.mpr ⟨(mem_free.mp ab).2,p.nd⟩,
    by rw [List.length_cons,p.ol,p.rank],by rw [List.map_cons,List.sum_cons]; omega⟩

theorem sufficient : Sufficient c R (voteN c h k u v) O := by
  intro x y hx hy same
  rw [Bool.eq_iff_iff,voteN_true,voteN_true,p.decision hx,p.decision hy,
    List.map_congr_left same]

#print axioms sufficient

end Transfers.Higher.Critical
