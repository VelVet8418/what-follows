import DimHeavyList
import DimLowPay

/-!
# Both W and the marked column have been asked

There are then two free positions in B. A positive ordinary value pays
for the last increase if available. Otherwise the later of j and the
final position of W paid, leaving a free zero in B.
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x : Row m} {R h k d s t : Nat} {u v : Int}
  {E A Y Z G U W B Q D N X : List (Fin m)} {i j a b : Fin m}
  {L M : List Nat} {rule pay : Rule m} {up : Bool}

theorem stay (z : Row m) (i : Fin m) (A U : List (Fin m)) : Choice z i A U [] A :=
  ⟨List.Perm.refl _,by simp,by simp⟩

def HeavyPay (z : Row m) (G W : List (Fin m)) (j : Fin m)
    (L M : List Nat) (pay : Rule m) : Prop :=
  ((∀ a ∈ G, z a = 0) ∧ pay = markRule W j M.length) ∨
    ((∃ P n, L = P ++ [n] ∧ 0 < n) ∧ pay = fun _ _ => 0)

theorem heavy_pay (z : Row m) (G W : List (Fin m)) (j : Fin m) (M : List Nat) :
    ∃ L pay, L.Perm (G.map z) ∧ HeavyPay z G W j L M pay := by
  rcases donor_order z G with zero | ⟨L,n,perm,pos⟩
  · exact ⟨G.map z,_,List.Perm.refl _,.inl ⟨zero,rfl⟩⟩
  exact ⟨_,_,perm,.inr ⟨⟨L,n,rfl,pos⟩,rfl⟩⟩

theorem HeavyPay.unpaid (mode : HeavyPay z G W j L M pay) (slot : FinalSlot W Q M s x a)
    (nw : W.Nodup) (nq : Q.Nodup) (jw : j ∉ W) (left : ¬ (j ∈ Q ∧ W ⊆ Q)) :
    Unpaid pay Q := by
  rcases mode with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨f,_,charges,last⟩ := slot.charge nw nq jw
    exact charges.unpaid (fun fq => left (last fq))
  exact fun _ _ _ _ => rfl

theorem Solo.heavy_end (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (nq : Q.Nodup) (bound : Q.length ≤ d) (up : Bool)
    (perm : L.Perm (G.map z)) (mode : HeavyPay z G W j L M pay)
    (pkt : Deal c z x R h k s u v (i :: G) [] A W Q D N X L i j b)
    (slot : FinalSlot W Q M s x a) (obs : Follows rule Q x)
    (done : j ∈ Q ∧ W ⊆ Q) :
    OpenAt c R (voteN c h k u v) (charged (i :: G) up rule pay) Q := by
  have ch := stay z i A U
  have nb := (make_pool sh.st sh.pre sh.parts ch).nd
  obtain ⟨unseen,free⟩ := sh.enough ch nq bound pkt done.2 done.1
  have st := pkt.stock
  have bq : b ∉ Q := fun h => unseen (oneFree_of_all st.member (st.last h))
  rcases mode with ⟨zero,rfl⟩ | ⟨⟨P,n,rfl,positive⟩,rfl⟩
  · obtain ⟨f,roles,charges,_⟩ := slot.charge sh.parts.nw nq sh.outsideW.2.1
    have pos : 0 < x f := by
      rcases roles with e | e
      · rw [e,pkt.jq]
        exact sh.st.jump.pos
      rw [e]
      exact slot.pos
    have fq : f ∈ Q := roles.elim (fun e => e ▸ done.1) (fun e => e ▸ done.2 slot.mem)
    obtain ⟨y,hy,tr,cut,yes⟩ := st.pay
      (roles.elim (fun e => .inl e) (fun e => .inr (.inl (e ▸ slot.mem)))) pos
    have follows := obs.changed (up := up) charges tr nb nq pkt.order (.inr bq)
    obtain ⟨a',an,aq⟩ := free
    have mem : x a' ∈ L := pkt.gn ▸ List.mem_map_of_mem (f := x) an
    obtain ⟨e,eg,eq⟩ := List.mem_map.mp (perm.subset mem)
    have ax := st.offN a' an
    have af : a' ≠ f := fun e => aq (e ▸ fq)
    have ab : a' ≠ b := fun e => ax (e ▸ st.inside)
    have ya : y a' = 0 := (tr.off a' af ab).symm.trans (eq.symm.trans (zero e eg))
    have room := (make_pool sh.st sh.pre sh.parts ch).room a' ((pkt.subset nb nq).2 an)
    have := sh.st.jump.room
    have := sh.st.jump.low
    have := sh.st.positive
    exact drop_at_cut hy cut yes follows
      ⟨b,st.inside,bq,by rw [tr.gain,st.head]; omega⟩
      ⟨a',ax,aq,by omega,by omega⟩
  obtain ⟨e,T,en,xe,order,_⟩ := pkt.last_slot
  have eq := (two_hidden nb nq order unseen).1
  obtain ⟨y,hy,tr,_,yes⟩ := st.pay (.inr (.inr en)) (by rw [xe]; exact positive)
  have unpaid : Unpaid (fun _ _ => 0) Q := fun _ _ _ _ => rfl
  have follows := obs.changed (up := up) (unpaid.charges eq) tr nb nq pkt.order (.inr bq)
  exact ⟨y,x,hy,st.hx,fun h => st.no (h.symm.trans yes),follows,
    fun i hi => (Batch.transfer_agree tr eq bq i hi).symm⟩

end Transfers.Dimension
