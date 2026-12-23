import SevenWideShape
namespace Transfers.SevenTight
set_option synthInstance.maxSize 4096
open SevenSmall ThirdPosition
variable {R : Nat} {c x y : Row 7} {V : Int} {i j k t : Col}

theorem Wide.edge (g : Wide c R V) (hi : i ∈ core) (hj : j ∈ core) (ne : i ≠ j)
    (fit : R ≤ c i+c j+c 5) (low : V+c i+c j ≤ (mass c core : Int)) : Edge c V i j := by
  have h := g.pair hi hj ne
  simp only [ite_eq_right (by decide : (4 : Nat) ≠ 3)] at h
  exact ⟨hi,hj,ne,low,by omega⟩

theorem Wide.pass_tail (g : Wide c R V) (hx : Feasible c R x)
    (yes : label c R V x = true) (ht : t ∉ core) (pos : 0 < x t) :
    (∃ i j, Edge c V i j ∧ 0 < x i ∧ 0 < x j ∧ x i+x j+x t=R) ∨
    (∀ y, Feasible c R y → Agree core x y → label c R V y = true) := by
  obtain ⟨⟨E,ne,le,full⟩,W,nw,lw,high⟩ := voteN_true.mp yes
  have te := present hx ne full pos
  have apart := g.toOrdered.tail_apart g.lower ht te hx ne le (by omega) nw lw high
  have size : (E.erase t).length = 2 := by rw [List.length_erase_of_mem te,le]
  obtain ⟨a,b,eq⟩ : ∃ a b, E.erase t = [a,b] := by
    generalize E.erase t = L at size ⊢
    match L with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at size
  have clean := ne.erase t
  rw [eq] at clean
  have ab : a ≠ b := by simpa using clean
  have ae : a ∈ E := List.mem_of_mem_erase (by rw [eq]; simp : a ∈ E.erase t)
  have be : b ∈ E := List.mem_of_mem_erase (by rw [eq]; simp : b ∈ E.erase t)
  have move (s : Col) (se : s ∈ E) (st : s ≠ t) (hs : s ∉ core) :
      ∀ y, Feasible c R y → Agree core x y → label c R V y = true := by
    have inn (l : Col) (out : l ∉ E) : l ∈ core := by
      have ls : l ≠ s := fun h => out (h ▸ se)
      have lt : l ≠ t := fun h => out (h ▸ te)
      exact (by decide : ∀ l s t : Col, s ∉ core → t ∉ core → s ≠ t → l ≠ s → l ≠ t →
        l ∈ core) l s t hs ht st ls lt
    intro y hy read
    have zero (l) (miss : l ∉ E) : y l = 0 := by
      rw [← read l (inn l miss)]
      exact Gap.outside_zero ne (by have := hx.2; omega : total x ≤ (E.map x).sum) miss
    have same : W.map (other c y) = W.map (other c x) := by
      apply List.map_congr_left
      intro l hl
      simp [other,read l (inn l (fun h => apart l h hl))]
    refine voteN_true.mpr ⟨⟨E,ne,le,?_⟩,W,nw,lw,by rw [same]; exact high⟩
    have := Batch.total_supported ne zero
    have := hy.2
    omega
  by_cases ha : a ∈ core
  · by_cases hb : b ∈ core
    · have lead := core_leading g.toOrdered
      have nd : (a :: b :: W).Nodup := by simp [nw,ab,apart a ae,apart b be]
      have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo nd
        (by rw [List.length_cons,List.length_cons,lw,lead.len]; decide)
      have weak := Six.sum_mono (other c x) c W (fun _ _ => Nat.sub_le _ _)
      have tot := Batch.subtotal_le ne x
      have := hx.2
      have := hx.1 a
      have := hx.1 b
      have := Nat.le_trans (hx.1 t) (g.toOrdered.tail_le ht)
      rw [Batch.list_mass x te,eq] at full tot
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at full tot ub
      have low : V+c a+c b ≤ (mass c core : Int) := by unfold mass; omega
      have := g.drop ha
      have := g.drop hb
      exact .inl ⟨a,b,g.edge ha hb ab (by omega) low,by omega,by omega,by omega⟩
    exact .inr (move b be (ne.mem_erase_iff.mp (by rw [eq]; simp : b ∈ E.erase t)).1 hb)
  exact .inr (move a ae (ne.mem_erase_iff.mp (by rw [eq]; simp : a ∈ E.erase t)).1 ha)

theorem Wide.agree_core (g : Wide c R V) (hx : Feasible c R x) (hy : Feasible c R y)
    (yes : label c R V x = true) (read : Agree core x y)
    (no : ∀ i j, Edge c V i j → 0 < x i → 0 < x j → ∀ t, t ∉ core → 0 < x t → False) :
    label c R V y = true := by
  by_cases tail : ∃ t, t ∉ core ∧ 0 < x t
  · obtain ⟨t,ht,pos⟩ := tail
    rcases g.pass_tail hx yes ht pos with ⟨i,j,e,a,b,_⟩|h
    · exact False.elim (no i j e a b t ht pos)
    exact h y hy read
  have off (t) (ht : t ∉ core) : x t = 0 := Nat.eq_zero_of_not_pos (fun h => tail ⟨t,ht,h⟩)
  have nd : core.Nodup := by decide
  have eq := same_full nd hx hy read (by
    unfold mass; rw [← Batch.total_supported nd off,hx.2]; exact Nat.le_refl _)
  rw [← eq]
  exact yes

#print axioms Wide.agree_core
end Transfers.SevenTight
