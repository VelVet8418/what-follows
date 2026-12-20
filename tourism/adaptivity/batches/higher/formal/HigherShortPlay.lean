import HigherShortRows

/-!
# Forcing every column outside the second witness in the prefix
-/

namespace Transfers.Higher

open Transfers.Dimension Transfers.One

variable {m : Nat} {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z U W K C Q D N X : List (Fin m)} {i j b : Fin m}

namespace Ready

variable (r : Ready c z w R h k d s u v E A Y Z U W i j)
include r

theorem hidden_high (ch : Choice z i A U K C)
    (fixed : ∀ a ∈ U, a ∉ K → s < z a)
    (nq : Q.Nodup) (miss : ¬ i :: U ⊆ Q)
    (pkt : Deal c z x R h k s u v (i :: (K ++ [])) K C W Q D N X [] i j b)
    (tr : Transfer j b x y) : ∃ a ∈ i :: U, a ∉ Q ∧ s < y a := by
  have bo := (r.values ch nq pkt).1 pkt.stock.member
  by_cases bq : b ∈ Q
  · have full := pkt.stock.last bq
    obtain ⟨a,ao,aq⟩ : ∃ a ∈ i :: U, a ∉ Q := by
      apply Classical.byContradiction
      intro h
      exact miss (fun {a} ha => Decidable.byContradiction fun e => h ⟨a,ha,e⟩)
    have au := (List.mem_cons.mp ao).resolve_left
      (fun eq => aq (eq.symm ▸ full List.mem_cons_self))
    have ak : a ∉ K := fun e => aq (full (by simp [e]))
    have aa := ((r.sh.parts.u a).mp au).2.1
    have ac := (List.mem_append.mp (ch.split.mem_iff.mpr aa)).resolve_left ak
    refine ⟨a,ao,aq,?_⟩
    rw [← tr.off a (fun e => r.jo (e ▸ ao)) (fun e => aq (e.symm ▸ bq)),(pkt.fixed a ac).2]
    exact fixed a au ak
  exact ⟨b,bo,bq,by rw [tr.gain,pkt.stock.head]; exact Nat.lt_succ_of_le r.sh.st.jump.low⟩

theorem hidden_low {L : List Nat} {t : Nat} (low : t < s)
    (nq : Q.Nodup) (bound : Q.length ≤ d)
    (pkt : Deal c z x R h k s u v (i :: (K ++ [])) K C W Q D N X [] i j b)
    (sup : Supplies W Q (L ++ [t]) x)
    (tr : Transfer j b x y) :
    ∃ a, a ∉ i :: U ∧ a ∉ X ∧ a ∉ Q ∧ y a < s ∧ y a < c a := by
  have size : d ≤ W.length := by simpa using r.sh.sized.1
  by_cases full : W ⊆ Q
  · have jq : j ∉ Q := by
      intro h
      have nd := List.nodup_cons.mpr ⟨r.sh.outsideW.2.1,r.sh.parts.nw⟩
      have len := nd.length_le_of_subset (show j :: W ⊆ Q from
        fun {a} ha => (List.mem_cons.mp ha).elim (fun e => e ▸ h) (fun w => full w))
      rw [List.length_cons] at len
      omega
    have := tr.loss
    have := pkt.stock.cut.low j pkt.stock.offj
    have := pkt.stock.hx.1 j
    exact ⟨j,r.jo,pkt.stock.offj,jq,by omega,by omega⟩
  obtain ⟨a,T,order,places,last⟩ := last_order r.sh.parts.nw nq
    (by have := r.env.lower; omega)
  have aw := places.subset List.mem_cons_self
  have aq : a ∉ Q := fun h => full (last h)
  have value : x a = t := by
    have values : (T ++ [a]).map x = L ++ [t] := by rw [← order]; exact sup
    have rev := congrArg List.reverse values
    simp at rev
    exact rev.1
  have ax := pkt.stock.offW a aw
  have xa : y a = t := (tr.off a (fun e => r.sh.outsideW.2.1 (e ▸ aw))
    (fun e => ax (e.symm ▸ pkt.stock.inside))).symm.trans value
  have := r.sh.room a aw
  have := r.sh.st.jump.low
  exact ⟨a,r.wo a aw,ax,aq,by omega,by omega⟩

theorem realize : ∃ rule, Play c R h k d s u v (i :: U) Y rule := by
  obtain ⟨K,C,ch,high⟩ := r.mobile
  have nonempty : W ≠ [] := by
    intro eq
    have := r.sh.sized.1
    simp [eq] at this
    have := r.env.lower
    omega
  obtain ⟨l,lw,low⟩ : ∃ l ∈ W, z l < s := by
    apply Classical.byContradiction
    intro none
    exact r.sh.heavy_of_short r.env.short
      (.inr ⟨nonempty, fun a h => Nat.le_of_not_gt fun lt => none ⟨a,h,lt⟩⟩)
  let M := (W.erase l).map z ++ [z l]
  have pm : M.Perm (W.map z) :=
    List.perm_append_comm.trans ((List.perm_cons_erase lw).symm.map z)
  have len : W.length = M.length := by simpa using pm.length_eq.symm
  have small (t) (ht : t ∈ M) : t ≤ s := by
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (pm.subset ht)
    exact eq ▸ r.sh.small a ha
  let B := i :: (K ++ [])
  let rule := baseRule B W (K.map z ++ [] ++ [z i]) M z
  refine ⟨charged B true rule (fun _ a => if a = j then 1 else 0),?_⟩
  intro Q nq bound miss
  obtain ⟨x,b,D,N,X,pkt,sup,obs⟩ := r.sh.arrange ch nq
    (L := []) (List.Perm.refl _) len pm.sum_nat small
  obtain ⟨y,hy,tr,cut,yes⟩ := pkt.stock.pay (.inl rfl)
    (by rw [pkt.jq]; exact r.sh.st.jump.pos)
  have wx (a) (ha : a ∈ W) : x a ≤ s := by
    have mem := (inOrder_perm r.sh.parts.nw nq).symm.subset ha
    exact small _ (sup ▸ List.mem_map_of_mem (f := x) mem)
  have charge : Charges (fun _ a => if a = j then 1 else 0) Q j := fun _ _ _ _ => rfl
  have pool := make_pool r.sh.st r.sh.pre r.sh.parts ch
  exact ⟨y,X,r.live ch nq pkt wx hy tr cut yes,
    obs.changed charge tr pool.nd nq pkt.order (.inl rfl),
    r.hidden_high ch high nq miss pkt tr,r.hidden_low low nq bound pkt sup tr⟩

theorem fiber : ∃ x b, Fiber c x R h k d s u v (i :: U) Y b := by
  obtain ⟨_,play⟩ := r.realize
  exact force_fiber r.env play

end Ready

theorem short_fiber {G : List (Fin m)} (pos : ∀ t, 0 < c t)
    (depth : 2 ≤ d) (short : d < h) (sh : Solo c z w R h k d u v E i j A s Y Z G U W) :
    ∃ x b O, Fiber c x R h k d s u v O Y b := by
  obtain ⟨x,y,B,V,T,L,sh'⟩ := fill_gaps short sh _ (Nat.le_refl _)
  obtain ⟨r,b,out⟩ := (prepare pos depth short sh').fiber
  exact ⟨r,b,_,out⟩

#print axioms short_fiber

end Transfers.Higher
