import DimTail

/-!
# Exchanging a unit column for a larger capacity
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


variable {w : Fin m}

theorem swap_parts (bo : b ∈ O) (wy : w ∈ Y) :
    ((w :: O.erase b) ++ (b :: Y.erase w)).Perm (O ++ Y) := by
  have pm := (List.perm_cons_erase bo).append (List.perm_cons_erase wy)
  apply List.Perm.trans _ pm.symm
  rw [List.cons_append,List.cons_append]
  apply List.Perm.trans (List.perm_middle.cons w)
  apply List.Perm.trans (List.Perm.swap _ _ _)
  exact (List.perm_middle.cons b).symm

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem nonunit (bo : b ∈ O) (wy : w ∈ Y) (big : c w < c b) : 2 ≤ z b := by
  have pos := p.positive b bo
  apply Nat.le_of_not_gt
  intro small
  have ib : i ≠ b := by
    have := p.least w (List.mem_append.mpr (.inr wy))
    intro e
    rw [e] at this
    omega
  let r := answerAt z w 1
  have same (a) (ha : a ∈ O) : r a = z a := by
    have aw : a ≠ w := fun h => p.oy ha (h ▸ wy)
    simp [r,answerAt,aw]
  have eq : (O.erase b).map r = (O.erase b).map z :=
    List.map_congr_left (fun a ha => same a (List.mem_of_mem_erase ha))
  have mass : ((w :: O.erase b).map r).sum = (O.map z).sum := by
    rw [List.map_cons,List.sum_cons,eq,((List.perm_cons_erase bo).map z).sum_nat,
      List.map_cons,List.sum_cons]
    have : r w = 1 := by simp [r,answerAt]
    omega
  have more : (Y.map c).sum < ((b :: Y.erase w).map c).sum := by
    rw [((List.perm_cons_erase wy).map c).sum_nat,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    omega
  have new : Support c r R h k d u v (w :: O.erase b) (b :: Y.erase w) J i j := by
    refine ⟨p.lim,p.ranks,((swap_parts bo wy).append_right J).trans p.perm,
      ((List.perm_cons_erase bo).length_eq.symm.trans p.os),
      ((List.perm_cons_erase wy).length_eq.symm.trans p.ys),p.js,
      List.mem_cons_of_mem _ ((List.mem_erase_of_ne ib).mpr p.oi),p.jj,
      fun a ha => p.least a ((swap_parts bo wy).subset ha),p.most,?_,?_,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · simp [h,r,answerAt]
      have ao := List.mem_of_mem_erase h
      rw [same a ao]
      exact p.positive a ao
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        simp [r,answerAt]
        exact p.lim.pos w
      have ao := List.mem_of_mem_erase h
      rw [same a ao]
      exact p.fit a ao
    · rw [same i p.oi]
      exact p.room
    · rw [mass]
      exact p.mass
    · exact p.first
    have := p.second
    omega
  have := p.tight
  have := new.tight
  omega

theorem replaced (hx : Feasible c R x) (wy : w ∈ Y) (miss : b ∉ Y.erase w)
    (empty : ∀ a ∈ Y.erase w, x a = 0) (large : c w ≤ other c x b + 1) :
    AboveN (other c x) k v := by
  have zero : (Y.erase w).map (other c x) = (Y.erase w).map c :=
    List.map_congr_left fun a ha => by simp [other,empty a ha]
  have old := p.second
  rw [((List.perm_cons_erase wy).map c).sum_nat,List.map_cons,List.sum_cons] at old
  refine ⟨b :: Y.erase w,List.nodup_cons.mpr ⟨miss,p.ynd.erase w⟩,
    (List.perm_cons_erase wy).length_eq.symm.trans p.ys,?_⟩
  rw [List.map_cons,List.sum_cons,zero]
  have := hx.1 b
  omega

end Support

end Transfers.Dimension
