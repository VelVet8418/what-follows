import DimShiftOrder

/-!
# The capacity alternatives on O
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


namespace Support

variable (p : Support c z R h k d u v O Y J i j)
  (r : Shift c z x R h k u v O Y J j b w)
include p r


theorem vacant (bound : Q.length ≤ d) : ∃ a, a ∉ Q ∧ x a = 0 := by
  have ex : ∃ e, e ∉ Y ∧ x e = 0 := by
    rcases r.hole with ⟨zb,_⟩ | ⟨_,zj⟩
    · exact ⟨b,p.oy r.bo,zb⟩
    exact ⟨j,fun h => p.yj h p.jj,zj⟩
  obtain ⟨e,ey,zero⟩ := ex
  have nd : (e :: Y.erase w).Nodup := List.nodup_cons.mpr
    ⟨fun h => ey (List.mem_of_mem_erase h),p.ynd.erase w⟩
  obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nd
    (by rw [List.length_cons,List.length_erase_of_mem r.wy,p.ys]; have := p.short; omega)
  refine ⟨a,aq,?_⟩
  rcases List.mem_cons.mp ha with h | h
  · rw [h,zero]
  exact r.empty a (List.mem_of_mem_erase h) (p.ynd.mem_erase_iff.mp h).1

private theorem extra (reason : c b ≠ c w ∨ 2 ≤ J.length) :
    ∃ e, (e = b ∧ 2 ≤ x b) ∨ (e ∈ J ∧ x e = 1) := by
  have := r.balance
  by_cases large : 2 ≤ x b
  · exact ⟨b,.inl ⟨rfl,large⟩⟩
  rcases r.hole with ⟨_,one⟩ | ⟨pos,_⟩
  · exact ⟨j,.inr ⟨p.jj,one⟩⟩
  have sz := reason.resolve_left (by omega)
  obtain ⟨e,ej,miss⟩ := untouched (Q := [j]) p.jnd (by simp; omega)
  exact ⟨e,.inr ⟨ej,r.tail _ ej (fun h => miss (by simp [h]))⟩⟩

private theorem hidden (reason : c b ≠ c w ∨ 2 ≤ J.length)
    (bound : Q.length ≤ d) (all : ties c x O b w ⊆ Q) :
    ∃ a, a ∉ Q ∧ (2 ≤ x a ∨ (a ∉ b :: Y.erase w ∧ 0 < x a ∧ c a < c w)) := by
  obtain ⟨e,he⟩ := p.extra r reason
  have eo : e ∉ O.erase b := by
    intro h
    obtain ⟨eb,mem⟩ := p.ond.mem_erase_iff.mp h
    rcases he with h | h
    · exact eb h.1
    exact p.oj mem h.1
  have wy : w ∉ O.erase b := fun h => p.oy (List.mem_of_mem_erase h) r.wy
  have we : w ≠ e := by
    intro eq
    rcases he with h | h
    · exact p.oy r.bo ((eq.trans h.1) ▸ r.wy)
    exact p.yj (eq ▸ r.wy) h.1
  have nd : (w :: e :: O.erase b).Nodup := by
    simp [we,wy,eo,p.ond.erase b]
  obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nd
    (by rw [List.length_cons,List.length_cons,List.length_erase_of_mem r.bo,p.os]; omega)
  have miss : a ∉ ties c x O b w := fun h => aq (all h)
  have aw : a ≠ w := fun h => miss (h ▸ List.mem_cons_self)
  refine ⟨a,aq,?_⟩
  rcases List.mem_cons.mp ((List.mem_cons.mp ha).resolve_left aw) with ae | rem
  · subst a
    rcases he with ⟨eq,two⟩ | ⟨ej,one⟩
    · rw [eq]
      exact .inl two
    have eb : e ≠ b := fun h => p.oj r.bo (h ▸ ej)
    have ey : e ∉ Y.erase w := fun h => p.yj (List.mem_of_mem_erase h) ej
    refine .inr ⟨by simp [eb,ey],by omega,?_⟩
    rw [p.ones e ej]
    have := p.atLeast r.wy
    omega
  obtain ⟨ab,ao⟩ := p.ond.mem_erase_iff.mp rem
  by_cases strong : 2 ≤ x a
  · exact .inl strong
  have ay : a ∉ Y.erase w := fun h => p.oy ao (List.mem_of_mem_erase h)
  have retain := r.retain a ao ab
  have pos := p.positive a ao
  refine .inr ⟨by simp [ab,ay],by omega,?_⟩
  by_cases big : c w < c a
  · have := p.nonunit ao r.wy big
    omega
  have ne : c a ≠ c w := fun h => miss (List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨rem,decide_eq_true ⟨h,by omega⟩⟩))
  omega

private theorem exclude (mn : Lowest c Y w) (two : 2 ≤ x w)
    (reason : c b ≠ c w ∨ 2 ≤ J.length) : False := by
  let V := ties c x O b w
  have wv : w ∈ V := List.mem_cons_self
  apply obstruction p.ok (lastRule V x w)
  intro Q nq bound
  obtain ⟨y,a,re,reply,_,ya,last⟩ := reserve_entry x (p.tied r) wv nq
  have shifted := p.rotate r re
  have good := shifted.live
  by_cases aq : a ∈ Q
  · have all := last aq
    obtain ⟨e,eq,choice⟩ := p.hidden r reason bound all
    obtain ⟨t,ty,tq⟩ := untouched (Q := Q) p.ynd
      (by rw [p.ys]; have := p.short; omega)
    have tw : t ≠ w := fun h => tq (h ▸ all wv)
    have target := (List.mem_erase_of_ne tw).mpr ty
    have ey := re.off e (fun h => eq (all h))
    have change : Change c R (voteN c h k u v) y e t := by
      rcases choice with big | ⟨out,pos,lt⟩
      · exact p.strong good (by omega) (shifted.empty t ty tw)
      exact p.send shifted mn (by have := shifted.wypos; omega) out (by omega)
        target (.inr (.inl lt))
    exact change.openAt good.feasible reply eq tq
  obtain ⟨e,eq,zero⟩ := p.vacant shifted bound
  exact (p.strong (a := a) good (by omega) zero).openAt good.feasible reply aq eq

omit r in
theorem restricted (mn : Lowest c Y w) (bo : b ∈ O) :
    c b + 2 ≤ c w ∨ (c b = c w ∧ J.length = 1) := by
  by_cases close : c w ≤ c b + 1
  · obtain ⟨x,r,two⟩ := p.shift bo mn.mem close
    have := List.length_pos_of_mem p.jj
    right
    apply Decidable.byContradiction
    intro no
    exact p.exclude r mn two (by omega)
  exact .inl (by omega)

end Support

#print axioms Support.restricted

end Transfers.Dimension
