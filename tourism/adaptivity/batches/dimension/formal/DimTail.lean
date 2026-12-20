import DimLayout

/-!
# The capacities on J are one

Use the extra unit at the last slot if j has already been observed.
Otherwise j carries two units. In both cases an unobserved donor remains.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


variable {B K S : List (Fin m)}

theorem find_pool (nb : B.Nodup) (ib : i ∈ B)
    (pos : ∀ a ∈ B, 0 < z a) (fit : ∀ a ∈ B, z a ≤ c a)
    (room : ∀ a ∈ B, z i + 1 ≤ c a) (ik : i ∉ K)
    (skip : ∀ a ∈ K, 2 ≤ z a) :
    ∃ S, Pool c z i B S ∧ ∀ a ∈ K, a ∉ S := by
  let S := B.filter (fun a => decide (a ∉ K ∧ z a ≤ z i + 1))
  have mem (a) : a ∈ S ↔ a ∈ B ∧ a ∉ K ∧ z a ≤ z i + 1 := by simp [S]
  have sub : S ⊆ B := fun {a} h => ((mem a).mp h).1
  refine ⟨S,⟨nb,sub,List.filter_sublist.nodup nb,(mem i).mpr ⟨ib,ik,by omega⟩,
    pos,fit,fun a h => ((mem a).mp h).2.2,fun a h => room a (sub h),?_⟩,
    fun a h e => ((mem a).mp e).2.1 h⟩
  intro a ha miss
  by_cases ak : a ∈ K
  · exact skip a ak
  have := Nat.lt_of_not_ge (fun small => miss ((mem a).mpr ⟨ha,ak,small⟩))
  omega

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


private theorem tail_rule (g : Pool c z i O S) (large : 2 ≤ c j) : False := by
  classical
  let L := reserve z i S
  let rule : Rule m := fun A a =>
    if a = j then (if (seen S A).length ≤ L.length then 0 else 2)
    else if a ∈ S then offer S (L ++ [if j ∈ A then z i + 1 else z i]) A
    else if a ∈ O then z a else if a ∈ Y then 0 else 1
  apply obstruction p.ok rule
  intro Q nq bound
  let early := Early S Q j L.length
  let n := if early then z i + 1 else z i
  let t := if early then 1 else 0
  let l := if early then 0 else 2
  have pos := p.positive i p.oi
  have config : (t = 1 ∧ l = 0 ∧ n = z i + 1) ∨ (t = 0 ∧ l = 2 ∧ n = z i) := by
    by_cases e : early <;> simp [t,l,n,e]
  obtain ⟨r,ans⟩ := g.serve (n := n) nq (by omega) (by omega)
  have jo : j ∉ O := fun h => p.oj h p.jj
  have jy : j ∉ Y := fun h => p.yj h p.jj
  have js : j ∉ S := fun h => jo (g.sub h)
  obtain ⟨w,wy,wq⟩ := untouched (Q := Q) p.ynd (by rw [p.ys]; have := p.short; omega)
  obtain ⟨x,good,xo,sy,sj⟩ := p.delayed_table ans wy large config
  have rep : Follows rule Q x := by
    intro A a C eq
    by_cases aj : a = j
    · subst a
      have e : early ↔ (seen S A).length ≤ L.length := Early.at_mark nq eq
      simp [rule,sj.atA,l,e]
    by_cases as' : a ∈ S
    · rw [xo a (g.sub as')]
      simp only [rule,ite_eq_right aj,ite_eq_left as']
      apply ans.reply eq as'
      intro len
      have e : early ↔ j ∈ A := Early.at_slot eq as' js len
      simp [n,e]
    rcases p.members a with ao | ay | ax
    · simp [rule,aj,as',ao,xo a ao,ans.fixed a as']
    · have no : a ∉ O := fun h => p.oy h ay
      have aw : a ≠ w := fun e => wq (by simp [eq,e])
      simp [rule,aj,as',no,ay,sy.away a ay aw]
    have no : a ∉ O := fun h => p.oj h ax
    have ny : a ∉ Y := fun h => p.yj h ax
    simp [rule,aj,as',no,ny,sj.away a ax aj]
  by_cases jq : j ∈ Q
  · have openO : ¬ O ⊆ Q := by
      intro all
      have sub : j :: O ⊆ Q := by simpa [List.cons_subset] using And.intro jq all
      have := (List.nodup_cons.mpr ⟨jo,p.ond⟩).length_le_of_subset sub
      rw [List.length_cons,p.os] at this
      omega
    have final : 2 ≤ n ∨ S ⊆ Q := by
      by_cases e : early
      · left
        simp [n,e]
        exact pos
      exact .inr (Early.late_mem nq e jq g.len)
    obtain ⟨a,ao,aq,two⟩ := ans.donor openO final
    obtain ⟨b,hb,bq⟩ := untouched (Q := w :: Q) (List.nodup_cons.mpr ⟨jy,p.ynd⟩)
      (by rw [List.length_cons,List.length_cons,p.ys]; have := p.short; omega)
    rw [List.mem_cons,not_or] at bq
    have by' := (List.mem_cons.mp hb).resolve_left (fun e => bq.2 (e ▸ jq))
    rw [← xo a ao] at two
    exact (p.strong good two (sy.away b by' bq.1)).openAt good.feasible rep aq bq.2
  have late : ¬early := fun e => jq (Early.mem e)
  have xj : 2 ≤ x j := by simp [sj.atA,l,late]
  have xw : x w = 0 := by simp [sy.atA,t,late]
  exact (p.strong good xj xw).openAt good.feasible rep jq wq

theorem ones (a) (ha : a ∈ J) : c a = 1 := by
  have upper := p.most a ha
  have := p.lim.pos a
  apply Decidable.byContradiction
  intro ne
  obtain ⟨S,g,_⟩ := find_pool p.ond p.oi p.positive p.fit
    (fun _ ha => p.highO ha) (K := []) (by simp) (by simp)
  exact p.tail_rule g (by omega)

end Support

#print axioms Support.ones

end Transfers.Dimension
