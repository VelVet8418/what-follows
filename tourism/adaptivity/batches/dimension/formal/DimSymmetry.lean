import DimValues

/-!
# A free pair in a symmetric block

An internal edge forces all but one of the positions. If the final
question is needed too, an independent change outside the block can
supply it. Stability is required only for the selected tables.
-/

namespace Transfers.Dimension

variable {m : Nat} {c x y z : Row m} {R d : Nat} {f : Row m → Bool}
  {V : List (Fin m)} {a b : Fin m}

theorem block_obstruction (ok : AdaptiveAtMost c R f d)
    (nv : V.Nodup) (av : a ∈ V) (bv : b ∈ V) (ab : a ≠ b)
    (sx : Stable c R f V x) (sy : Stable c R f V y)
    (flip : f x ≠ f y) (off : ∀ i, i ≠ a → i ≠ b → x i = y i)
    (size : d < V.length)
    (extra : V.length ≤ d+1 →
      ∃ z, Stable c R f V z ∧ f z ≠ f x ∧ ∀ i ∈ V, z i = x i) : False := by
  let D := (V.erase a).erase b
  have hb : b ∈ V.erase a := (List.mem_erase_of_ne ab.symm).mpr bv
  have p : (a :: b :: D).Perm V :=
    ((List.perm_cons_erase hb).symm.cons a).trans (List.perm_cons_erase av).symm
  have plan : (D ++ [a,b]).Perm V := List.perm_append_comm.trans p
  have vals : D.map y = D.map x := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨ib,mem⟩ := (nv.erase a).mem_erase_iff.mp hi
    exact (off i (nv.mem_erase_iff.mp mem).1 ib).symm
  let L := D.map x ++ [x a,x b]
  let rule : Rule m := fun P i => if i ∈ V then offer V L P else x i
  have len : V.length = L.length := by
    rw [← plan.length_eq]
    simp [L]
  apply obstruction ok rule
  intro Q nq bound
  obtain ⟨r,sup,perm,away⟩ := supply x nv nq len
  have old : Rearranged V x r :=
    ⟨perm.trans (by simpa only [L,List.map_append,List.map_cons,List.map_nil] using plan.map x),
      away⟩
  obtain ⟨hr,fr⟩ := sx r old
  have follow : Follows rule Q r := by
    intro P i T eq
    by_cases iv : i ∈ V
    · simpa [rule,iv] using sup.reply eq iv
    simp [rule,iv,away i iv]
  by_cases one : OneFree V Q
  · obtain ⟨i,_,sub⟩ := one
    have le := nv.length_le_of_subset sub
    rw [List.length_cons] at le
    have eq := same_size nv sub (by rw [List.length_cons]; omega)
    have all : Q ⊆ V := fun {_} h => eq.symm.subset (List.mem_cons_of_mem _ h)
    obtain ⟨z,sz,ne,same⟩ := extra (by omega)
    have moved : Rearranged V z (mix V z r) := by
      refine ⟨?_,fun k h => by simp [mix,h]⟩
      have fixed : V.map (mix V z r) = V.map r :=
        List.map_congr_left fun k hk => by simp [mix,hk]
      rw [fixed,List.map_congr_left same]
      exact old.vals
    obtain ⟨hz,fz⟩ := sz _ moved
    exact ⟨r,_,hr,hz,fun e => ne (fz.symm.trans (e.symm.trans fr)),follow,
      fun k hk => by simp [mix,all hk]⟩
  have given : (inOrder V Q).map r = (D.map x ++ [x a]) ++ [x b] := by
    simpa [L,Supplies] using sup
  obtain ⟨T,j,tail,_,_⟩ := last_value given
  have values : T.map r = D.map x ++ [x a] := by
    rw [tail] at given
    have e := congrArg List.reverse given
    simp at e
    exact e.2
  obtain ⟨P,i,shape,_,_⟩ := last_value values
  have order : inOrder V Q = P ++ [i,j] := by simp [tail,shape]
  have pp := inOrder_perm nv nq
  rw [order] at pp
  have nd := pp.nodup_iff.mpr nv
  obtain ⟨_,pair,dis⟩ := List.nodup_append.mp nd
  have ij : i ≠ j := by simpa using pair
  obtain ⟨iq,jq,_⟩ := two_hidden nv nq order one
  let w := answerAt (answerAt r i (y a)) j (y b)
  have same (k) (ki : k ≠ i) (kj : k ≠ j) : w k = r k := by simp [w,answerAt,ki,kj]
  have moved : Rearranged V y w := by
    constructor
    · have vP : P.map r = D.map x := by
        rw [shape] at values
        have e := congrArg List.reverse values
        simp at e
        exact e.2
      have vp' : P.map w = P.map r := List.map_congr_left fun k hk =>
        same k (dis k hk i (by simp)) (dis k hk j (by simp))
      apply (pp.symm.map w).trans
      apply List.Perm.trans _ (plan.map y)
      simp only [List.map_append,List.map_cons,List.map_nil,vp',vP,vals]
      simp [w,answerAt,ij]
    intro k miss
    have ki : k ≠ i := fun e => miss (e ▸ pp.subset (by simp))
    have kj : k ≠ j := fun e => miss (e ▸ pp.subset (by simp))
    rw [same k ki kj,away k miss]
    exact off k (fun e => miss (e ▸ av)) (fun e => miss (e ▸ bv))
  obtain ⟨hw,fw⟩ := sy w moved
  exact ⟨r,w,hr,hw,fun e => flip (fr.symm.trans (e.trans fw)),follow,
    fun k h => (same k (fun e => iq (e ▸ h)) (fun e => jq (e ▸ h))).symm⟩

end Transfers.Dimension
