import SevenWideZero
namespace Transfers.SevenTight
open SevenSmall ThirdPosition
variable {R : Nat} {c x y z : Row 7} {V : Int} {i j : Col} {Q M : List Col}

theorem Wide.plan (g : Wide c R V) (p : Partition Q M)
    (closed : ∀ a b, Edge c V a b → a ∈ Q → b ∈ Q)
    (isolated : ∀ a b, Edge c V a b → a ∉ Q →
      ∃ i j, M=[i,j] ∧ Edge c V i j ∧ (4 : Col) ∈ Q)
    (cost : ∀ i j, Edge c V i j → i ∈ Q → j ∈ Q → CoversThird c V M i j) : False := by
  apply g.loss
  apply two_batch_iff.mpr
  refine ⟨Q,?_⟩
  intro z _
  suffices SolvesBranch c R V Q M z by
    obtain ⟨B,len,ok⟩ := this
    refine ⟨B,by have := p.count; omega,?_⟩
    intro x y hx hy ax ay read
    exact Bool.eq_iff_iff.mpr ⟨ok x y hx hy ax ay read,
      ok y x hy hx ay ax (fun i hi => (read i hi).symm)⟩
  by_cases h : ∃ x, Feasible c R x ∧ Agree Q x z ∧ label c R V x = true ∧
      ∃ i j, Edge c V i j ∧ 0 < x i ∧ 0 < x j ∧ ∃ t, t ∉ core ∧ 0 < x t
  · obtain ⟨x,hx,ax,yes,i,j,e,live,live',t,ht,tail⟩ := h
    have it : i ≠ t := fun h => ht (h ▸ e.left)
    have jt : j ≠ t := fun h => ht (h ▸ e.right)
    have nd : [i,j,t].Nodup := by simp [e.ne,it,jt]
    have zero (l) (miss : l ∉ [i,j,t]) : x l = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      apply no_four hx yes (List.nodup_cons.mpr ⟨miss,nd⟩) rfl
      intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl|rfl <;> assumption
    have total := Batch.total_supported nd zero
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at total
    have := hx.2
    have off (k) (hk : k ∈ Q) (ki : k ≠ i) (kj : k ≠ j) : z k = 0 := by
      have kt : k ≠ t := fun h => ht (h ▸ p.q hk)
      rw [← ax k hk,zero k (by simp [ki,kj,kt])]
    by_cases qi : i ∈ Q
    · have qj := closed _ _ e qi
      have := ax i qi
      have := ax j qj
      exact g.pair_branch (w:=x t) p e qi qj (by omega) (by omega) (by omega) tail
        (Nat.le_trans (hx.1 t) (g.toOrdered.tail_le ht)) off (cost _ _ e qi qj)
    have qj : j ∉ Q := fun h => qi (closed _ _ e.symm h)
    obtain ⟨a,b,rfl,f,four⟩ := isolated i j e qi
    exact g.zero_branch p f four closed (fun k hk => off k hk
      (fun h => qi (h ▸ hk)) (fun h => qj (h ▸ hk)))
  refine ⟨M,Nat.le_refl _,?_⟩
  intro x y hx hy ax ay read yes
  apply g.agree_core hx hy yes
  · intro k hk
    rcases p.cover k hk with q|m
    · exact (ax k q).trans (ay k q).symm
    exact read k m
  exact fun i j e a b t ht pos => h ⟨x,hx,ax,yes,i,j,e,a,b,t,ht,pos⟩

#print axioms Wide.plan
end Transfers.SevenTight
