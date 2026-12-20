import TriChoiceColumn

/-!
# From a local change on either row to a decision on the whole branch

After fixing E, disagreement forces a boundary transfer. We can orient
it from failure to success and use whichever row failed as the first row.
-/

namespace Transfers.Triple.Selection

variable {m R d : Nat} {c x y z w : Row m} {u v : Int}
  {E L : List (Fin m)} {p b i j : Fin m}

private theorem exchange (hx : Feasible c R x) :
    voteN c 3 3 v u (other c x) = voteN c 3 3 u v x := by
  rw [Bool.eq_iff_iff, voteN_true, voteN_true, PassN, PassN, other_other hx]
  exact and_comm

variable (s : Setup c R d u v E p L) (laws : Laws c R d u v E p L)
  (back : Laws c (total c - R) d v u E p L)
  (first : Chosen c R u v E p L b) (second : Chosen c (total c - R) v u E p L b)

include s laws back first second

private theorem boundary (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (no : ¬ PassN c 3 3 u v z) (yes : PassN c 3 3 u v w) :
    DecidesOn c R (voteN c 3 3 u v) (E.erase b) z p := by
  by_cases high : AboveN z 3 u
  · have fail : ¬ AboveN (other c z) 3 v := fun h => no ⟨high,h⟩
    have pass : PassN c 3 3 v u (other c w) := by
      rw [← voteN_true, exchange hw]
      exact voteN_true.mpr yes
    have ok := decides (s.reverse hz) back bd.swap (other_feasible hz) (other_feasible hw)
      (Batch.comp_transfer tr hz hw) fail pass second
    intro a a' ha ha' az az' eq
    have out := ok _ _ (other_feasible ha) (other_feasible ha') (az.other_row c)
      (az'.other_row c) (congrArg (c p - ·) eq)
    rw [exchange ha, exchange ha'] at out
    exact out
  exact decides s laws bd hz hw tr high yes first

theorem edge (next : Sufficient c R (voteN c 3 3 u v) (E ++ [p]))
    (hx : Feasible c R x) (hy : Feasible c R y) (same : Agree E x y)
    (flip : voteN c 3 3 u v x ≠ voteN c 3 3 u v y) :
    DecidesOn c R (voteN c 3 3 u v) (E.erase b) y p := by
  obtain ⟨j, i, mj, mi, z, w, hz, hw, az, aw, tr, ne⟩ := local_flip hx hy same flip
  have bd : Batch.Boundary p L i j := by
    have hit := sufficient_iff_covers.mp next j i ⟨z,w,hz,hw,tr,ne⟩
    simp only [List.mem_append, List.mem_singleton, mj, mi, false_or] at hit
    rcases hit with rfl | rfl
    · exact .inr ⟨rfl, (s.off mi).resolve_left tr.distinct.symm⟩
    · exact .inl ⟨rfl, (s.off mj).resolve_left tr.distinct⟩
  have shift (a : Row m) (eq : Agree E a y)
      (ok : DecidesOn c R (voteN c 3 3 u v) (E.erase b) a p) :
      DecidesOn c R (voteN c 3 3 u v) (E.erase b) y p := by
    have ya := eq.symm.restrict (show E.erase b ⊆ E from fun {_} h => List.mem_of_mem_erase h)
    exact fun _ _ hh hk sy ty e => ok _ _ hh hk (sy.trans ya) (ty.trans ya) e
  by_cases pass : voteN c 3 3 u v z = true
  · have rev : Transfer i j w z :=
      ⟨tr.distinct.symm, tr.gain, tr.loss, fun k ki kj => (tr.off k kj ki).symm⟩
    exact shift w aw (boundary s laws back first second bd.swap hw hz rev
      (fun h => ne (pass.trans (voteN_true.mpr h).symm)) (voteN_true.mp pass))
  have yes : voteN c 3 3 u v w = true := by
    rw [← Bool.not_eq_false]
    exact fun h => ne ((Bool.eq_false_iff.mpr pass).trans h.symm)
  exact shift z az (boundary s laws back first second bd hz hw tr
    (fun h => pass (voteN_true.mpr h)) (voteN_true.mp yes))

#print axioms edge

end Transfers.Triple.Selection
