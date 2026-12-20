import DimLowPay

/-!
# One failed row with a low unobserved entry in W

The last ordinary donor, or the original marked donor, pays for an
increase at the final position of B. This construction also covers G empty.
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W K C F Q D N X : List (Fin m)} {i j b : Fin m}

theorem Solo.low (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (ch : Choice z i A U K C) (nf : F.Nodup) (sub : F ⊆ C)
    (high : ∀ a ∈ F, s < z a) (size : d ≤ G.length + K.length + F.length)
    (low : W = [] ∨ ∃ a ∈ W, z a < s) : False := by
  let B := i :: (K ++ G)
  obtain ⟨M,order,ends⟩ : ∃ M, M.Perm (W.map z) ∧
      (W ≠ [] → ∃ T n, M = T ++ [n] ∧ n < s) := by
    rcases low with empty | ⟨l,lw,little⟩
    · exact ⟨W.map z,List.Perm.refl _,fun ne => False.elim (ne empty)⟩
    exact ⟨(W.erase l).map z ++ [z l],
      List.perm_append_comm.trans ((List.perm_cons_erase lw).symm.map z),
      fun _ => ⟨_,_,rfl,little⟩⟩
  have len : W.length = M.length := by simpa using order.length_eq.symm
  have boundM (t) (ht : t ∈ M) : t ≤ s := by
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (order.subset ht)
    exact eq ▸ sh.small a ha
  have pool := make_pool sh.st sh.pre sh.parts ch
  have growth := sh.sized.1
  obtain ⟨L,pay,perm,charge⟩ := sh.low_charge ch
  let rule := baseRule B W (K.map z ++ L ++ [z i]) M z
  apply obstruction sh.st.ok (charged B true rule pay)
  intro Q nq bound
  obtain ⟨x,b,D,N,X,pkt,sup,obs⟩ := sh.arrange ch nq perm len order.sum_nat boundM
  obtain ⟨a,whereA,pos,payment,mark⟩ := charge nq bound pkt
  have st := pkt.stock
  have donor : a = j ∨ a ∈ W ∨ a ∈ N := whereA.elim (fun e => .inl e) (fun h => .inr (.inr h))
  obtain ⟨y,hy,tr,cut,yes⟩ := st.pay donor pos
  have replies := obs.changed (up := true) payment tr pool.nd nq pkt.order (.inl rfl)
  have notin : a ∉ X := whereA.elim (fun e => e ▸ st.offj) (st.offN a)
  have head : s < y b := by
    rw [tr.gain,st.head]
    exact Nat.lt_succ_of_le sh.st.jump.low
  apply drop_at_cut hy cut yes replies
  · by_cases bq : b ∈ Q
    · obtain ⟨f,hf,fq⟩ := leave_second pool.nd nf (fun f hf => pool.fixed f (sub hf))
        (by simp only [List.length_cons,List.length_append]; omega) bound (st.last bq)
      obtain ⟨fx,xf⟩ := pkt.fixed f (sub hf)
      have fa : f ≠ a := fun e => notin (e ▸ fx)
      have fb : f ≠ b := fun e => fq (e ▸ bq)
      exact ⟨f,fx,fq,by rw [← tr.off f fa fb,xf]; exact high f hf⟩
    exact ⟨b,st.inside,bq,head⟩
  by_cases all : W ⊆ Q
  · rcases mark all with aq | ⟨e,en,eq,xe⟩
    · have := st.cut.low a notin
      have := st.hx.1 a
      have := tr.loss
      exact ⟨a,notin,aq,by omega,by omega⟩
    have eb : e ≠ b := fun h => st.offN e en (h ▸ st.inside)
    have ea : e ≠ a := by intro h; subst e; omega
    have ye : y e = 0 := (tr.off e ea eb).symm.trans xe
    exact ⟨e,st.offN e en,eq,by rw [ye]; exact sh.st.positive,
      by rw [ye]; have := st.hx.1 e; have := sh.st.positive;
         have := Nat.le_trans sh.st.jump.room (pool.room e ((pkt.subset pool.nd nq).2 en));
         omega⟩
  have ne : W ≠ [] := fun eq => all (by simp [eq])
  obtain ⟨P,n,endM,little⟩ := ends ne
  obtain ⟨e,T,orderE,places,last⟩ := last_order sh.parts.nw nq (List.length_pos_iff.mpr ne)
  have ew := places.subset List.mem_cons_self
  have eq : e ∉ Q := fun seen => all (last seen)
  have xe : x e = n := by
    have values : (T ++ [e]).map x = M := by rw [← orderE]; exact sup
    have rev := congrArg List.reverse values
    simp [endM] at rev
    exact rev.1
  have eb : e ≠ b := fun h => st.offW e ew (h ▸ st.inside)
  have ea : e ≠ a := by
    intro h
    subst a
    rcases whereA with ej | en
    · exact sh.outsideW.2.1 (ej ▸ ew)
    exact sh.avoidW ch e ew ((pkt.subset pool.nd nq).2 en)
  have ye := (tr.off e ea eb).symm.trans xe
  have := sh.room e ew
  have := sh.st.jump.low
  exact ⟨e,st.offW e ew,eq,by omega,by omega⟩

end Transfers.Dimension
