import DimExchange

/-!
# A strict capacity gap at a minimum of Y

Attach w to O and reserve the value z i + 1 until the last slot.
The empty positions comprise j and Y with w removed. This single list
gives a target even when all the latter positions have been queried.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


variable {w : Fin m} {K S : List (Fin m)} {r : Row m}

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


private theorem augmented (wy : w ∈ Y) (base : Agree O y z) (unit : y w = 1)
    (ans : Served c y r i (w :: O) S Q (y i + 1)) :
    ∃ x, Feasible c R x ∧ cells x O + cells x Y + cells x J = h ∧
      Agree (w :: O) x r ∧ (∀ a ∈ Y.erase w, x a = 0) ∧ Single x J j 0 1 := by
  obtain ⟨x,xo,sy,sj⟩ := p.layout r wy (r w) 0
  have pos := ans.pos w List.mem_cons_self
  have mass := ans.mass
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,unit,
    List.map_congr_left base] at mass
  have cnt : cells r O + (if 0 < r w then 1 else 0) + (if 0 < 0 then 1 else 0) = d + 1 := by
    rw [cells_full (Q := O) (fun a ha => ans.pos a (List.mem_cons_of_mem _ ha)),p.os]
    simp [pos]
  obtain ⟨hx,num⟩ := p.finish xo sy sj (fun a ha => ans.fit a (List.mem_cons_of_mem _ ha))
    (ans.fit w List.mem_cons_self) (Nat.zero_le _) (by omega) cnt
  refine ⟨x,hx,num,?_,?_,sj⟩
  · intro a ha
    rcases List.mem_cons.mp ha with aw | ao
    · rw [aw,sy.atA]
    exact xo a ao
  intro a ha
  exact sy.away a (List.mem_of_mem_erase ha) (p.ynd.mem_erase_iff.mp ha).1

private theorem gap (wy : w ∈ Y) (ik : i ∉ K) (skip : ∀ b ∈ K, b ∈ O ∧ 2 ≤ z b)
    (bad : c i = c w ∨ ∃ b ∈ K, c w ≤ c b - z b + 1) : False := by
  let y := answerAt z w 1
  have wo : w ∉ O := fun h => p.oy h wy
  have base : Agree O y z := by
    intro a ha
    have aw : a ≠ w := fun h => wo (h ▸ ha)
    simp [y,answerAt,aw]
  have unit : y w = 1 := by simp [y,answerAt]
  have yi := base i p.oi
  have pos := p.positive i p.oi
  have nb := List.nodup_cons.mpr ⟨wo,p.ond⟩
  obtain ⟨S,g,out⟩ := find_pool (z := y) (c := c) nb
    (List.mem_cons_of_mem w p.oi) (K := K)
    (by
      intro a ha
      rcases List.mem_cons.mp ha with e | ao
      · rw [e,unit]
        omega
      rw [base a ao]
      exact p.positive a ao)
    (by
      intro a ha
      rcases List.mem_cons.mp ha with e | ao
      · rw [e,unit]
        exact p.lim.pos w
      rw [base a ao]
      exact p.fit a ao)
    (by
      intro a ha
      rw [yi]
      rcases List.mem_cons.mp ha with e | ao
      · rw [e]
        exact p.highY wy
      exact p.highO ao)
    ik (fun b h => by rw [base b (skip b h).1]; exact (skip b h).2)
  let rule : Rule m := fun A a =>
    if a ∈ S then offer S (reserve y i S ++ [y i + 1]) A
    else if a ∈ w :: O then y a else if a ∈ J ∧ a ≠ j then 1 else 0
  apply obstruction p.ok rule
  intro Q nq bound
  obtain ⟨r,ans⟩ := g.serve (n := y i + 1) nq (by omega) (Nat.le_refl _)
  obtain ⟨x,hx,num,xb,empty,sj⟩ := p.augmented wy base unit ans
  have not_y (b) (hb : b ∈ w :: O) : b ∉ Y.erase w := by
    intro h
    obtain ⟨bw,by'⟩ := p.ynd.mem_erase_iff.mp h
    exact p.oy ((List.mem_cons.mp hb).resolve_left bw) by'
  have second : AboveN (other c x) k v := by
    rcases bad with eq | ⟨b,bk,large⟩
    · have wi : w ≠ i := fun e => wo (e ▸ p.oi)
      obtain ⟨a,ha,e⟩ := ans.kept w List.mem_cons_self wi
      have low : c i ≤ c a := by
        apply p.least
        rcases List.mem_cons.mp ha with aw | ao
        · simp [aw,wy]
        exact List.mem_append.mpr (.inl ao)
      apply p.replaced hx wy (not_y a ha) empty
      rw [other,xb a ha,e,unit]
      omega
    have bo := (skip b bk).1
    have hb := List.mem_cons_of_mem w bo
    apply p.replaced hx wy (not_y b hb) empty
    rw [other,xb b hb,ans.fixed b (out b bk),base b bo]
    exact large
  have good := p.live hx num second
  have follow : Follows rule Q x := by
    intro A a C eq
    by_cases mem : a ∈ S
    · rw [xb a (g.sub mem)]
      simpa only [rule,ite_eq_left mem] using ans.supplies.reply eq mem
    by_cases ab : a ∈ w :: O
    · simp only [rule,ite_eq_right mem,ite_eq_left ab,xb a ab,ans.fixed a mem]
    simp only [rule,ite_eq_right mem,ite_eq_right ab]
    rcases p.members a with ao | ay | aj
    · exact False.elim (ab (List.mem_cons_of_mem _ ao))
    · have aw : a ≠ w := fun h => ab (by simp [h])
      simp [p.yj ay,empty a ((List.mem_erase_of_ne aw).mpr ay)]
    by_cases e : a = j
    · simp [e,sj.atA]
    simp [aj,e,sj.away a aj e]
  have hidden : ¬ w :: O ⊆ Q := by
    intro all
    have := nb.length_le_of_subset all
    rw [List.length_cons,p.os] at this
    omega
  obtain ⟨a,ha,aq,two⟩ := ans.donor hidden (.inl (by omega))
  have jy : j ∉ Y.erase w := fun h => p.yj (List.mem_of_mem_erase h) p.jj
  obtain ⟨b,hb,bq⟩ := untouched (Q := Q) (List.nodup_cons.mpr ⟨jy,p.ynd.erase w⟩)
    (by rw [List.length_cons,List.length_erase_of_mem wy,p.ys]; have := p.short; omega)
  have zero : x b = 0 := by
    rcases List.mem_cons.mp hb with e | h
    · rw [e,sj.atA]
    exact empty _ h
  rw [← xb a ha] at two
  exact (p.strong good two zero).openAt hx follow aq bq

theorem strict (wy : w ∈ Y) : c i < c w := by
  have le := p.least w (List.mem_append.mpr (.inr wy))
  exact Nat.lt_of_le_of_ne le fun eq => p.gap (K := []) wy (by simp) (by simp) (.inl eq)

theorem margin (wy : w ∈ Y) (bo : b ∈ O) (big : c w < c b) :
    c b - z b + 2 ≤ c w := by
  have ib : i ≠ b := by
    have := p.strict wy
    intro e
    rw [e] at this
    omega
  apply Nat.le_of_not_gt
  intro small
  apply p.gap (K := [b]) wy (by simp [ib])
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨bo,p.nonunit bo wy big⟩
  exact .inr ⟨b,by simp,by omega⟩

end Support

#print axioms Support.strict
#print axioms Support.margin

end Transfers.Dimension
