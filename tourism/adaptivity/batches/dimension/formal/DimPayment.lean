import DimDeal

/-!
# Realizing a reply schedule by a single unit transfer
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W K C B Q D N X : List (Fin m)} {i j a b : Fin m}
  {L M : List Nat} {rule pay : Rule m} {up : Bool}

def baseRule (B W : List (Fin m)) (L M : List Nat) (z : Row m) : Rule m :=
  fun A a => if a ∈ B then offer B L A else if a ∈ W then offer W M A else z a

def charged (B : List (Fin m)) (up : Bool) (rule pay : Rule m) : Rule m :=
  fun A a => rule A a + (if up ∧ a ∈ B ∧ (seen B A).length + 1 = B.length then 1 else 0)
    - pay A a

def Charges (pay : Rule m) (Q : List (Fin m)) (a : Fin m) : Prop :=
  ∀ A i C, Q = A ++ i :: C → pay A i = if i = a then 1 else 0

def Unpaid (pay : Rule m) (Q : List (Fin m)) : Prop :=
  ∀ A i C, Q = A ++ i :: C → pay A i = 0

theorem Charges.unpaid (ch : Charges pay Q a) (aq : a ∉ Q) : Unpaid pay Q := by
  intro A i C eq
  have ia : i ≠ a := fun e => aq (by simp [eq,e])
  rw [ch _ _ _ eq,ite_eq_right ia]

theorem Unpaid.charges (no : Unpaid pay Q) (aq : a ∉ Q) : Charges pay Q a := by
  intro A i C eq
  have ia : i ≠ a := fun e => aq (by simp [eq,e])
  rw [no _ _ _ eq,ite_eq_right ia]

theorem Follows.unchanged (obs : Follows rule Q x) (no : Unpaid pay Q) :
    Follows (charged B false rule pay) Q x := by
  intro A i C eq
  simp [charged,no _ _ _ eq,obs _ _ _ eq]

theorem Follows.changed (obs : Follows rule Q x) (ch : Charges pay Q a)
    (tr : Transfer a b x y) (nb : B.Nodup) (nq : Q.Nodup)
    (order : inOrder B Q = D ++ [b]) (lift : up = true ∨ b ∉ Q) :
    Follows (charged B up rule pay) Q y := by
  have p := inOrder_perm nb nq
  have hb := p.subset (show b ∈ inOrder B Q by simp [order])
  have len : B.length = D.length + 1 := by rw [← p.length_eq,order]; simp
  intro A i C eq
  have isb : (up = true ∧ i ∈ B ∧ (seen B A).length + 1 = B.length) ↔ i = b := by
    constructor
    · rintro ⟨_,hi,size⟩
      exact (slot_index nb nq order eq hi).mp (by omega)
    intro e
    subst i
    exact ⟨lift.resolve_right (fun miss => miss (by simp [eq])),hb,
      by rw [(slot_index nb nq order eq hb).mpr rfl,len]⟩
  unfold charged
  rw [ch _ _ _ eq,← obs _ _ _ eq]
  simp only [isb]
  by_cases ia : i = a
  · subst i
    rw [tr.loss]
    simp [tr.distinct]
  by_cases ib : i = b
  · subst i
    simp [tr.gain,ia]
  simp [ia,ib,tr.off i ia ib]

/-- First serve W in its own order, then construct the nominal values
of B. Their interleaving is handled by the common history Q. -/
theorem Solo.arrange (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (ch : Choice z i A U K C) (nq : Q.Nodup)
    (perm : L.Perm (G.map z))
    (len : W.length = M.length) (sum : M.sum = (W.map z).sum)
    (small : ∀ v ∈ M, v ≤ s) :
    ∃ x b D N X,
      Deal c z x R h k s u v (i :: (K ++ G)) K C W Q D N X L i j b ∧
      Supplies W Q M x ∧
      Follows (baseRule (i :: (K ++ G)) W (K.map z ++ L ++ [z i]) M z) Q x := by
  obtain ⟨r,sup,pr,off⟩ := supply z sh.parts.nw nq len
  have low : ∀ a ∈ W, r a ≤ s :=
    fun a ha => small _ (pr.subset (List.mem_map_of_mem ha))
  obtain ⟨y,new⟩ := sh.redistribute (pr.sum_nat.trans sum) low off
  obtain ⟨iw,jw,aw⟩ := sh.outsideW
  have ri := off i iw
  have rj := off j jw
  have rk : K.map r = K.map z := List.map_congr_left (fun a ha =>
    off a (aw a (ch.split.subset (List.mem_append.mpr (.inl ha)))))
  have rg : G.map r = G.map z := List.map_congr_left (fun a ha =>
    off a (fun m => ((sh.parts.g a).mp ha).2.2 ((sh.parts.w a).mp m).2.2))
  have ch' : Choice r i A U K C := by
    refine ⟨ch.split,ch.sub,?_⟩
    intro a ha
    rw [ri,off a (aw a (ch.split.subset (List.mem_append.mpr (.inl ha))))]
    exact ch.bound a ha
  obtain ⟨x,b,D,N,X,pkt,rest⟩ := new.deal (L := L) ch' nq (by rw [rg]; exact perm)
  have sup' : Supplies W Q M x := by
    have same : ∀ a ∈ inOrder W Q, x a = r a := fun a ha =>
      rest a (sh.avoidW ch a ((inOrder_perm sh.parts.nw nq).subset ha))
    unfold Supplies
    rw [List.map_congr_left same]
    exact sup
  have assigned := pkt.assigned
  rw [rk,ri] at assigned
  refine ⟨x,b,D,N,X,⟨?_,assigned,pkt.order,?_,pkt.gn,?_,pkt.jq.trans rj⟩,sup',?_⟩
  · rw [←ri]
    exact pkt.stock
  · rw [←rk]
    exact pkt.kd
  · intro a ha
    have same := off a (aw a (ch.split.subset (List.mem_append.mpr (.inr ha))))
    exact ⟨(pkt.fixed a ha).1,(pkt.fixed a ha).2.trans same⟩
  intro P a T eq
  unfold baseRule
  by_cases ab : a ∈ i :: (K ++ G)
  · rw [ite_eq_left ab]
    exact assigned.reply eq ab
  rw [ite_eq_right ab]
  by_cases wa : a ∈ W
  · rw [ite_eq_left wa]
    exact sup'.reply eq wa
  rw [ite_eq_right wa,rest a ab,off a wa]

end Transfers.Dimension
