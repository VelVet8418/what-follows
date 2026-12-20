import DimLevel

/-!
# No capacity exactly one above the minimum on Y

Instead of materializing a matching, use two oversized sets. The first
leaves a donor. The second leaves either a donor of strictly smaller
capacity or a target of strictly larger capacity.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


private theorem available (mn : Lowest c Y w) (bo : b ∈ O) (cb : c b = c w)
    (ty : t ∈ Y) (tq : t ∈ Q) (bound : Q.length ≤ d) :
    ∃ a e, a ∈ j :: O.erase b ∧ a ∉ Q ∧ e ∈ Y.erase t ∧ e ∉ Q ∧
      (c a < c w ∨ c w < c e) := by
  have jo : j ∉ O := fun h => p.oj h p.jj
  have jy : j ∉ Y := fun h => p.yj h p.jj
  have ju : j ∉ unequal c w (O ++ Y) := by simp [jo,jy]
  have nd := List.nodup_cons.mpr
    ⟨ju,unequal_nd c w (List.nodup_append.mp p.nd).1⟩
  have size : Q.length < (j :: unequal c w (O ++ Y)).length := by
    have len := level_count c w (O ++ Y)
    rw [List.length_append,p.os,p.ys] at len
    rw [List.length_cons]
    have := p.level_bound mn
    omega
  obtain ⟨f,hf,fq⟩ := untouched nd size
  have target : ∃ e ∈ Y.erase t, e ∉ Q := by
    obtain ⟨e,ey,eq⟩ := untouched (Q := Q) p.ynd
      (by rw [p.ys]; have := p.short; omega)
    exact ⟨e,(List.mem_erase_of_ne (fun h : e = t => eq (h ▸ tq))).mpr ey,eq⟩
  rcases List.mem_cons.mp hf with fj | rest
  · obtain ⟨e,he,eq⟩ := target
    refine ⟨j,e,List.mem_cons_self,by rw [← fj]; exact fq,he,eq,.inl ?_⟩
    rw [p.ones j p.jj]
    have := p.atLeast mn.mem
    omega
  obtain ⟨mem,ne⟩ := mem_unequal.mp rest
  rcases List.mem_append.mp mem with fo | fy
  · obtain ⟨e,he,eq⟩ := target
    have fb : f ≠ b := fun h => ne (h ▸ cb)
    have le := (p.dominance mn).low f (p.oy fo)
    exact ⟨f,e,List.mem_cons_of_mem _ ((List.mem_erase_of_ne fb).mpr fo),fq,he,eq,
      .inl (Nat.lt_of_le_of_ne le ne)⟩
  have ft : f ≠ t := fun h => fq (h ▸ tq)
  have gt := Nat.lt_of_le_of_ne (mn.low _ fy) (Ne.symm ne)
  have to' : t ∉ O := fun h => p.oy h ty
  have jt : j ≠ t := fun h => jy (h ▸ ty)
  have nd' : (t :: j :: O.erase b).Nodup := by
    have jm : j ∉ O.erase b := fun h => jo (List.mem_of_mem_erase h)
    have tm : t ∉ O.erase b := fun h => to' (List.mem_of_mem_erase h)
    simp [jt.symm,jm,tm,p.ond.erase b]
  obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nd'
    (by rw [List.length_cons,List.length_cons,List.length_erase_of_mem bo,p.os]; omega)
  exact ⟨a,f,(List.mem_cons.mp ha).resolve_left (fun h => aq (h ▸ tq)),aq,
    (List.mem_erase_of_ne ft).mpr fy,fq,.inr gt⟩

theorem no_next (mn : Lowest c Y w) (ty : t ∈ Y) : c t ≠ c w + 1 := by
  intro next
  obtain ⟨b,bo,cb,_⟩ := p.has_equal mn
  obtain ⟨x,r,two⟩ := p.shift bo ty (by omega)
  have zero : x b = 0 := by have := r.balance; omega
  have one : x j = 1 := by have := r.hole; omega
  apply obstruction p.ok (fun _ => x)
  intro Q _ bound
  have rep : Follows (fun _ => x) Q x := fun _ _ _ _ => rfl
  by_cases tq : t ∈ Q
  · obtain ⟨a,e,ha,aq,he,eq,kind⟩ := p.available mn bo cb ty tq bound
    have facts : a ≠ b ∧ a ∉ Y ∧ 0 < x a ∧ c a ≤ c w := by
      rcases List.mem_cons.mp ha with aj | rem
      · subst a
        exact ⟨fun h => p.oj bo (h ▸ p.jj),fun h => p.yj h p.jj,by omega,
          by rw [p.ones j p.jj]; exact p.lim.pos w⟩
      obtain ⟨ab,ao⟩ := p.ond.mem_erase_iff.mp rem
      exact ⟨ab,p.oy ao,Nat.lt_of_lt_of_le (p.positive a ao) (r.retain a ao ab),
        (p.dominance mn).low a (p.oy ao)⟩
    obtain ⟨ab,ay,pos,le⟩ := facts
    have miss : a ∉ b :: Y.erase t :=
      fun h => ay (List.mem_of_mem_erase ((List.mem_cons.mp h).resolve_left ab))
    have change := p.send r mn (by omega) miss pos he
      (.inr (kind.imp_right (fun big => ⟨le,by omega,big⟩)))
    exact change.openAt r.live.feasible rep aq eq
  obtain ⟨e,eq,empty⟩ := p.vacant r bound
  exact (p.strong r.live two empty).openAt r.live.feasible rep tq eq

end Support

#print axioms Support.no_next

end Transfers.Dimension
