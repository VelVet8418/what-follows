import DimMinimum

/-!
# Replacing w in the second witness by a column b in O

The same construction works when w has minimum capacity and when
it has one more than the minimum. A large value at w can later
be moved to an equally capacious column.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


structure Shift (c z x : Row m) (R h k : Nat) (u v : Int)
    (O Y J : List (Fin m)) (j b w : Fin m) : Prop where
  live : Live c x R h k u v
  bo : b ∈ O
  wy : w ∈ Y
  balance : x b + c w = c b + 1
  retain : ∀ a ∈ O, a ≠ b → z a ≤ x a
  wypos : 0 < x w
  empty : ∀ a ∈ Y, a ≠ w → x a = 0
  tail : ∀ a ∈ J, a ≠ j → x a = 1
  hole : (x b = 0 ∧ x j = 1) ∨ (0 < x b ∧ x j = 0)

theorem changed_sum (nd : Q.Nodup) (ha : a ∈ Q) (x : Row m) (n : Nat) :
    (Q.map (answerAt x a n)).sum + x a = (Q.map x).sum + n := by
  have eq : (Q.erase a).map (answerAt x a n) = (Q.erase a).map x :=
    List.map_congr_left fun t ht => by simp [answerAt,(nd.mem_erase_iff.mp ht).1]
  rw [cut_sum ha _,cut_sum ha x,eq]
  have : answerAt x a n a = n := by simp [answerAt]
  omega

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem atLeast (wy : w ∈ Y) : 3 ≤ c w := by
  have := p.strict wy
  have := p.room
  have := p.positive i p.oi
  omega

private theorem amounts (bo : b ∈ O) (wy : w ∈ Y) (close : c w ≤ c b + 1) :
    ∃ β n q l : Nat, β + c w = c b + 1 ∧ 2 ≤ q ∧ q ≤ c w ∧ n ≤ 1 ∧
      (b = i → n = 0) ∧ β + n + q + l = z b + 2 ∧
      ((β = 0 ∧ l = 1) ∨ (0 < β ∧ l = 0)) := by
  have := p.atLeast wy
  have := p.positive b bo
  have := p.fit b bo
  have := p.strict wy
  by_cases lt : c b < c w
  · exact ⟨0,0,z b + 1,1,by omega,by omega,by omega,by omega,fun _ => rfl,by omega,
      .inl ⟨rfl,rfl⟩⟩
  have bi : b ≠ i := by intro e; rw [e] at lt; omega
  by_cases eq : c b = c w
  · by_cases one : z b = 1
    · exact ⟨1,0,2,0,by omega,by omega,by omega,by omega,fun _ => rfl,by omega,
        .inr ⟨by omega,rfl⟩⟩
    exact ⟨1,1,z b,0,by omega,by omega,by omega,by omega,fun h => False.elim (bi h),
      by omega,.inr ⟨by omega,rfl⟩⟩
  have := p.margin wy bo (by omega)
  exact ⟨c b + 1 - c w,1,z b + c w - c b,0,by omega,by omega,by omega,by omega,
    fun h => False.elim (bi h),by omega,.inr ⟨by omega,rfl⟩⟩

theorem shift (bo : b ∈ O) (wy : w ∈ Y) (close : c w ≤ c b + 1) :
    ∃ x, Shift c z x R h k u v O Y J j b w ∧ 2 ≤ x w := by
  obtain ⟨β,n,q,l,bal,two,fit,lo,bi,mass,hole⟩ := p.amounts bo wy close
  let f := answerAt z b β
  let g := answerAt f i (f i + n)
  have atB : g b = β := by
    by_cases eq : b = i
    · have := bi eq
      simp [g,f,answerAt,eq,this]
    simp [g,f,answerAt,eq]
  have outside (a) (ha : a ∈ O) (ab : a ≠ b) : z a ≤ g a ∧ g a ≤ c a := by
    by_cases ai : a = i
    · subst a
      have room := p.room
      simp [g,f,answerAt,ab]
      omega
    simp [g,f,answerAt,ab,ai,p.fit a ha]
  have sum : (O.map g).sum + q + l = (O.map z).sum + 2 := by
    have first : (O.map f).sum + z b = (O.map z).sum + β := changed_sum p.ond bo z β
    have second : (O.map g).sum + f i = (O.map f).sum + (f i + n) :=
      changed_sum p.ond p.oi f _
    omega
  have num : cells g O + (if 0 < q then 1 else 0) + (if 0 < l then 1 else 0) = d+1 := by
    have rest : cells g (O.erase b) = (O.erase b).length := by
      apply cells_full
      intro a ha
      obtain ⟨ab,ao⟩ := p.ond.mem_erase_iff.mp ha
      exact Nat.lt_of_lt_of_le (p.positive a ao) (outside a ao ab).1
    rw [cells_perm (List.perm_cons_erase bo) g]
    change cells g ([b] ++ O.erase b) + _ + _ = _
    rw [cells_append,rest,List.length_erase_of_mem bo,p.os,ite_eq_left (by omega : 0 < q)]
    have := p.lim.depth
    rcases hole with ⟨h,l0⟩ | ⟨h,l0⟩
    · simp [cells,atB,h,l0]
      omega
    simp [cells,atB,h,l0]
    omega
  have bounded (a) (ha : a ∈ O) : g a ≤ c a := by
    by_cases ab : a = b
    · rw [ab,atB]
      have := p.atLeast wy
      omega
    exact (outside a ha ab).2
  obtain ⟨x,xo,sy,sj⟩ := p.layout g wy q l
  obtain ⟨hx,count⟩ := p.finish xo sy sj bounded fit (by have := p.lim.pos j; omega) sum num
  have xb := (xo b bo).trans atB
  have second : AboveN (other c x) k v := by
    apply p.replaced (b := b) hx wy
    · exact fun e => p.oy bo (List.mem_of_mem_erase e)
    · exact fun a ha => sy.away a (List.mem_of_mem_erase ha) (p.ynd.mem_erase_iff.mp ha).1
    rw [other,xb]
    omega
  refine ⟨x,⟨p.live hx count second,bo,wy,by omega,?_,by rw [sy.atA]; omega,
    sy.away,sj.away,by rw [xb,sj.atA]; exact hole⟩,by rw [sy.atA]; exact two⟩
  intro a ha ab
  rw [xo a ha]
  exact (outside a ha ab).1

end Support

#print axioms Support.shift

end Transfers.Dimension
