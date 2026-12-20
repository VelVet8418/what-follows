import DimHeavyEnd

/-!
# Closing the heavy case of a single failed row
-/

namespace Transfers.Dimension

variable {m : Nat} {c z w x : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W Q D N X : List (Fin m)} {i j a b : Fin m}
  {L M : List Nat} {rule pay : Rule m} {up : Bool}

namespace Solo

variable (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
include sh

private theorem partial_heavy (short : d < h)
    (nq : Q.Nodup) (bound : Q.length ≤ d)
    (condition : up = true ↔ G.length + W.length = d ∧ ∀ e ∈ A, z e = c e)
    (pkt : Deal c z x R h k s u v (i :: G) [] A W Q D N X L i j b)
    (slot : FinalSlot W Q M s x a) (obs : Follows rule Q x)
    (unpaid : Unpaid pay Q) (left : ¬ (j ∈ Q ∧ W ⊆ Q)) :
    OpenAt c R (voteN c h k u v) (charged (i :: G) up rule pay) Q := by
  have ch := stay z i A U
  have pool := make_pool sh.st sh.pre sh.parts ch
  have nb : (i :: G).Nodup := pool.nd
  have st := pkt.stock
  have room := sh.st.jump.room
  have level := sh.st.jump.low
  have sub : ∀ e ∈ W, e ∉ i :: G := sh.avoidW ch
  have count := sh.sized.1
  have many : d+1 ≤ (i :: G).length + W.length := by rw [List.length_cons]; omega
  by_cases raised : up = true ∨ b ∉ Q
  · obtain ⟨f,roles,positive,fq⟩ : ∃ f, (f = j ∨ f ∈ W) ∧ 0 < x f ∧ f ∉ Q := by
      by_cases aq : a ∈ Q
      · exact ⟨j,.inl rfl,by rw [pkt.jq]; exact sh.st.jump.pos,
          fun jq => left ⟨jq,slot.last aq⟩⟩
      exact ⟨a,.inr slot.mem,slot.pos,aq⟩
    have fx : f ∉ X := roles.elim (fun e => e ▸ st.offj) (st.offW f)
    obtain ⟨y,hy,tr,cut,yes⟩ := st.pay
      (roles.elim (fun e => .inl e) (fun h => .inr (.inl h))) positive
    have seen := obs.changed (unpaid.charges fq) tr nb nq pkt.order raised
    apply drop_at_cut hy cut yes seen
    · by_cases bq : b ∈ Q
      · obtain ⟨tight,full⟩ := condition.mp (raised.resolve_right (fun h => h bq))
        obtain ⟨ae,large⟩ := sh.full_A_of_short short tight
        obtain ⟨e,ea,eq⟩ := leave_second (B := [b]) (by simp) sh.st.jump.nd
          (fun e ea h => pool.fixed e ea ((List.mem_singleton.mp h).symm ▸ st.member))
          (by simp only [List.length_cons,List.length_nil]; omega) bound
          (by intro t ht; exact (List.mem_singleton.mp ht) ▸ bq)
        obtain ⟨ex,xe⟩ := pkt.fixed e ea
        have ef : e ≠ f := fun h => fx (h ▸ ex)
        have eb : e ≠ b := fun h => eq (h ▸ bq)
        have := (sh.st.frame.dom e (ae ea)).1
        exact ⟨e,ex,eq,by rw [← tr.off e ef eb,xe,full e ea]; omega⟩
      exact ⟨b,st.inside,bq,by rw [tr.gain,st.head]; omega⟩
    have := st.hx.1 f
    have := st.cut.low f fx
    have := tr.loss
    exact ⟨f,fx,fq,by omega,by omega⟩
  have bq := Decidable.byContradiction (fun e => raised (.inr e))
  have no : up = false := Bool.eq_false_iff.mpr (fun h => raised (.inl h))
  subst up
  have all := st.last bq
  have aq : a ∉ Q := by
    intro h
    obtain ⟨e,ew,eq⟩ := leave_second nb sh.parts.nw sub (by omega) bound all
    exact eq (slot.last h ew)
  have seen := obs.unchanged (B := i :: G) unpaid
  by_cases one : OneFree W Q
  · obtain ⟨exactCount,only⟩ := all_but_one nb sh.parts.nw sub many bound all one
    have ev : G.length + W.length = d := by rw [List.length_cons] at exactCount; omega
    have existsRoom : ∃ e ∈ A, z e < c e := by
      apply Classical.byContradiction
      intro no
      have full : ∀ e ∈ A, z e = c e := by
        intro e ea
        exact Nat.le_antisymm (sh.st.hz.1 e) (Nat.le_of_not_gt fun lt => no ⟨e,ea,lt⟩)
      exact Bool.false_ne_true (condition.mpr ⟨ev,full⟩)
    obtain ⟨e,ea,le⟩ := existsRoom
    have eq : e ∉ Q := fun h => (List.mem_append.mp (only h)).elim
      (pool.fixed e ea) (sh.outsideW.2.2 e ea)
    obtain ⟨ex,xe⟩ := pkt.fixed e ea
    exact st.flip_inside slot.pos slot.mem ex (by rw [xe]; exact le) aq eq seen
  obtain ⟨e,ew,ne,eq,high⟩ := slot.two one
  have := sh.room e ew
  exact st.flip_outside slot.pos slot.mem ew high (by omega) ne.symm aq eq seen

/-- A threshold singleton is included because it supplies the same final
donor as the longer list, without ever using a two-position move. -/
theorem heavy_of_short (short : d < h)
    (many : s < (W.map z).sum ∨ (W ≠ [] ∧ ∀ a ∈ W, s ≤ z a)) : False := by
  obtain ⟨M,t,len,sum,small,pos,tail⟩ := heavy_list sh.parts.nw sh.small sh.st.positive many
  obtain ⟨L,pay,perm,mode⟩ := heavy_pay z G W j M
  obtain ⟨up,condition⟩ : ∃ up : Bool,
      up = true ↔ G.length + W.length = d ∧ ∀ e ∈ A, z e = c e := by
    by_cases h : G.length + W.length = d ∧ ∀ e ∈ A, z e = c e
    · exact ⟨true,iff_of_true rfl h⟩
    exact ⟨false,iff_of_false Bool.false_ne_true h⟩
  let rule := baseRule (i :: G) W (L ++ [z i]) (M ++ [t]) z
  apply obstruction sh.st.ok (charged (i :: G) up rule pay)
  intro Q nq bound
  obtain ⟨x,b,D,N,X,pkt,sup,obs⟩ := sh.arrange (stay z i A U) nq perm len sum small
  obtain ⟨a,slot⟩ := final_slot sh.parts.nw nq sup pos tail
  by_cases done : j ∈ Q ∧ W ⊆ Q
  · exact sh.heavy_end nq bound up perm mode pkt slot obs done
  exact sh.partial_heavy short nq bound condition pkt slot obs
    (mode.unpaid slot sh.parts.nw nq sh.outsideW.2.1 done) done

theorem heavy (lim : Limit c R h k d u v)
    (many : s < (W.map z).sum ∨ (W ≠ [] ∧ ∀ a ∈ W, s ≤ z a)) : False :=
  sh.heavy_of_short (lim.short sh.st.frame).1 many

end Solo

#print axioms Solo.heavy

end Transfers.Dimension
