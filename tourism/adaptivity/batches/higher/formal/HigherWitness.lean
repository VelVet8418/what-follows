import HigherCapacity

/-!
# The second-row witness after concentrating the residual mass
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d s : Nat} {u v : Int}
  {O Y T : List (Fin m)} {a b w : Fin m}

theorem forced_member (tr : Transfer w b x y) (nd : T.Nodup) (len : T.length = k)
    (gt : v < (↑(T.map x).sum : Int)) (fail : ¬ AboveN y k v) :
    w ∈ T ∧ ∀ a, a ∉ T → x a < x w := by
  have needed (L : List (Fin m)) (nl : L.Nodup) (ll : L.length = k)
      (big : v < (↑(L.map x).sum : Int)) : w ∈ L := by
    apply Decidable.byContradiction
    intro miss
    have eq := transfer_sum tr nl
    rw [ite_eq_right miss] at eq
    exact fail ⟨L,nl,ll,by split at eq <;> omega⟩
  have wt := needed T nd len gt
  refine ⟨wt,?_⟩
  intro a at'
  apply Nat.lt_of_not_ge
  intro ge
  have wa : w ≠ a := fun e => at' (e ▸ wt)
  have fresh : a ∉ T.erase w := fun e => at' (List.mem_of_mem_erase e)
  rw [cut_sum wt x] at gt
  have mem := needed (a :: T.erase w)
    (List.nodup_cons.mpr ⟨fresh,nd.erase w⟩) ((List.perm_cons_erase wt).length_eq.symm.trans len)
    (by rw [List.map_cons,List.sum_cons]; omega)
  exact (List.mem_cons.mp mem).elim wa nd.not_mem_erase

theorem above_short (nd : T.Nodup) (le : T.length ≤ h) (hm : h ≤ m)
    (gt : u < (↑(T.map x).sum : Int)) : AboveN x h u := by
  let F := free (List.finRange m) T
  have pm := partition_by nd (List.nodup_finRange m) (fun {_} _ => List.mem_finRange _)
  have len : T.length + F.length = m := by
    simpa only [List.length_append,List.length_finRange] using pm.length_eq
  have sub := List.take_sublist (h-T.length) F
  let A := F.take (h-T.length)
  have na : A.Nodup := sub.nodup (free_nd (List.nodup_finRange m))
  have sep (a) (at' : a ∈ T) : a ∉ A := fun e => (mem_free.mp (sub.subset e)).2 at'
  exact ⟨T ++ A,no_repeat nd na sep,by
    unfold A
    rw [List.length_append,List.length_take]
    omega,by
    rw [List.map_append,List.sum_append]
    omega⟩

theorem minimum_at (c : Row m) (ne : Y ≠ []) :
    ∃ w ∈ Y, ∀ a ∈ Y, c w ≤ c a := by
  have ne' : Y.map c ≠ [] := fun e => ne (List.map_eq_nil_iff.mp e)
  obtain ⟨hit,low⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne')
  obtain ⟨w,wy,eq⟩ := List.mem_map.mp hit
  exact ⟨w,wy,fun a ha => by rw [eq]; exact low _ (List.mem_map_of_mem ha)⟩

namespace Fiber

variable (p : Fiber c z R h k d s u v O Y b)
include p

theorem rank_size : h ≤ m := by
  have := nodup_size p.yd
  have := p.yl
  have := p.ranks
  omega

theorem minimum : ∃ w ∈ Y, ∀ a ∈ Y, c w ≤ c a := by
  have := p.yl
  have := p.ranks
  have := p.short
  exact minimum_at c (List.length_pos_iff.mp (by omega))

theorem concentrated (wy : w ∈ Y) :
    ∃ x y, Feasible c R x ∧ Feasible c R y ∧ Transfer b w x y ∧
      Agree O z x ∧ x w = left R z O ∧
      (∀ a, a ∉ O → a ≠ w → x a = 0) ∧
      AboveN (other c x) k v ∧ ¬ AboveN (other c y) k v := by
  have room := p.capacity wy
  obtain ⟨x,hx,same,val,off⟩ := put_one p.nd (fun i _ => p.hz.1 i) (p.offO wy)
    (by omega : left R z O ≤ c w) p.mass.1
  obtain ⟨y,hy,tr,fail⟩ := p.lose hx same (p.offO wy) (by omega)
  refine ⟨x,y,hx,hy,tr,same,val,off,(p.pass x hx same).2,fun right => fail ⟨?_,right⟩⟩
  have nd := List.nodup_cons.mpr ⟨p.offO wy,p.nd⟩
  have len : (w :: O).length ≤ h := by rw [List.length_cons,p.ol]; exact p.short
  apply above_short nd len p.rank_size
  have eq := transfer_sum tr nd
  rw [ite_eq_left (List.mem_cons_of_mem w p.last),ite_eq_left List.mem_cons_self] at eq
  have big := p.mass.2
  have sum := p.sum
  rw [List.map_cons,List.sum_cons,val,← List.map_congr_left same] at eq
  omega

theorem witness (wy : w ∈ Y) (mn : ∀ a ∈ Y, c w ≤ c a) :
    v + 1 + (↑(left R z O) : Int) = ↑(Y.map c).sum ∧
    (∀ a ∈ O, c a-z a + left R z O < c w) ∧
    ∀ a, a ∉ O → a ∉ Y → c a + left R z O < c w := by
  obtain ⟨x,y,hx,hy,tr,same,val,off,⟨T,nt,len,gt⟩,fail⟩ := p.concentrated wy
  have rev := Batch.comp_transfer tr hx hy
  obtain ⟨wt,low⟩ := forced_member rev nt len gt fail
  have sub : Y ⊆ T := by
    intro a ay
    apply Decidable.byContradiction
    intro miss
    have aw : a ≠ w := fun e => miss (e.symm ▸ wt)
    have lt := low a miss
    have := mn a ay
    have := off a (p.offO ay) aw
    unfold other at lt
    omega
  have pm := same_size p.yd sub (p.yl.trans len.symm)
  have gap (a) (ay : a ∉ Y) : c a - x a + left R z O < c w := by
    have lt := low a (fun e => ay (pm.symm.subset e))
    unfold other at lt
    omega
  refine ⟨?_,?_,?_⟩
  · have cap := mass_other_sum (U := Y) (x := x) (c := c) (fun a _ => hx.1 a)
    have load := only_sum (x := x) p.yd wy (fun a ha => off a (p.offO ha))
    have delta := transfer_sum rev p.yd
    rw [ite_eq_left wy,ite_eq_right (p.sep b p.last)] at delta
    have bound : (↑(Y.map (other c y)).sum : Int) ≤ v :=
      Int.le_of_not_gt fun e => fail ⟨Y,p.yd,p.yl,e⟩
    rw [← (pm.map (other c x)).sum_nat] at gt
    omega
  · intro a ao
    rw [same a ao]
    exact gap a (p.sep _ ao)
  intro a ao ay
  have eq := gap a ay
  rw [off a ao (fun e => ay (e.symm ▸ wy)),Nat.sub_zero] at eq
  exact eq

end Fiber

#print axioms Fiber.witness

end Transfers.Higher
