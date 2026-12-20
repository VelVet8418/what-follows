import DimSingleton

/-!
# Data for the support test

The first threshold is the total itself, so passing the first test amounts
to having at most h positive positions. Here d + |J| = h ≤ k.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


structure Support (c z : Row m) (R h k d : Nat) (u v : Int)
    (O Y J : List (Fin m)) (i j : Fin m) : Prop where
  lim : Limit c R h k d u v
  ranks : h ≤ k
  perm : (O ++ Y ++ J).Perm (List.finRange m)
  os : O.length = d
  ys : Y.length = k
  js : d + J.length = h
  oi : i ∈ O
  jj : j ∈ J
  least : ∀ a ∈ O ++ Y, c i ≤ c a
  most : ∀ a ∈ J, c a ≤ c j
  positive : ∀ a ∈ O, 0 < z a
  fit : ∀ a ∈ O, z a ≤ c a
  room : z i < c i
  mass : R = (O.map z).sum + J.length + 1
  first : u = (↑R : Int) - 1
  second : v + 2 ≤ (↑(Y.map c).sum : Int)

theorem one_sum (ones : ∀ a ∈ Q, x a = 1) : (Q.map x).sum = Q.length := by
  have eq : Q.map x = Q.map (fun _ => 1) := List.map_congr_left ones
  rw [eq,List.map_const',List.sum_replicate_nat,Nat.mul_one]

namespace Corner

variable {w : Row m} {s : Nat} {E A Z G U W : List (Fin m)}
variable (p : Corner c z w R h k d u v E i j A s Y Z G U W)
include p

theorem oneJ : z j = 1 := by
  have := p.sh.st.jump.pos
  have := p.sh.st.jump.small j p.sh.st.frame.ij.symm p.sh.st.jump.mj
  have := p.unit
  omega

theorem oneY : (Y.map z).sum = 1 := by
  obtain ⟨a,ha⟩ := p.common
  have ay := (mem_seen.mp ha).2
  have sub := same_size (show [a].Nodup by simp)
    (show [a] ⊆ seen Y A by simpa using ha)
    (by simp [p.sole])
  have empty (b) (hb : b ∈ Y.erase a) : z b = 0 := by
    have by' := List.mem_of_mem_erase hb
    have ba : b ∉ A := by
      intro ba
      have only := sub.symm.subset (mem_seen.mpr ⟨ba,by'⟩)
      obtain rfl : b = a := List.mem_singleton.mp only
      exact p.sh.pre.nd.not_mem_erase hb
    exact p.emptyW b ((p.sh.parts.w b).mpr ⟨p.inE by',ba,by'⟩)
  rw [((List.perm_cons_erase ay).map z).sum_nat,List.map_cons,List.sum_cons,
    p.overlap a ha,p.unit,Compact.sum_zero empty,Nat.add_zero]

theorem toSupport :
    Support c z R h k d u v (i :: U) Y (j :: free A E) i j := by
  obtain ⟨nil,size,all⟩ := p.geometry.2 p.sole
  have cover : (U ++ Y).Perm E := by simpa [nil] using p.cover
  have perm : ((i :: U) ++ Y ++ (j :: free A E)).Perm (List.finRange m) := by
    rw [List.cons_append,List.cons_append]
    exact ((List.perm_middle.trans ((cover.append_right _).cons j)).cons i).trans all
  have os : (i :: U).length = d := by simpa [nil] using p.exactCount.symm
  have ys := p.sh.pre.len
  have f := p.sh.st.frame
  have cr := p.sh.st.jump
  have pos := p.sh.st.positive
  refine ⟨p.lim,p.ranks,perm,os,ys,?_,List.mem_cons_self,List.mem_cons_self,?_,?_,?_,
    fun a _ => p.sh.st.hz.1 a,cr.room,?_,?_,?_⟩
  · have len := perm.length_eq
    rw [List.length_append,List.length_append,List.length_finRange] at len
    omega
  · intro a ha
    rw [List.cons_append,List.mem_cons] at ha
    exact ha.elim (fun e => by rw [e]; exact Nat.le_refl _) fun h => (f.dom a (cover.subset h)).1
  · intro a ha
    rcases List.mem_cons.mp ha with e | h
    · rw [e]
      exact Nat.le_refl _
    obtain ⟨aa,ae⟩ := mem_free.mp h
    exact (f.tail a ae (fun e => cr.mi (e ▸ aa)) (fun e => cr.mj (e ▸ aa))).2
  · intro a ha
    rcases List.mem_cons.mp ha with e | h
    · rw [e]
      exact Nat.lt_of_lt_of_le pos cr.low
    exact Nat.lt_of_lt_of_le pos (cr.high a ((p.sh.parts.u a).mp h).2.1)
  · have ones (a) (ha : a ∈ j :: free A E) : z a = 1 := by
      rcases List.mem_cons.mp ha with e | h
      · rw [e]
        exact p.oneJ
      obtain ⟨aa,ae⟩ := mem_free.mp h
      exact (p.fixed a aa (fun h => ae ((p.sh.parts.u a).mp h).1)).trans p.unit
    have eq := (perm.map z).sum_nat
    rw [List.map_append,List.map_append,List.sum_append,List.sum_append,p.oneY,
      one_sum ones,← total,p.sh.st.hz.2] at eq
    omega
  · have nd : (j :: i :: A).Nodup := by simp [f.ij.symm,cr.mj,cr.mi,cr.nd]
    have off (a) (ha : a ∉ j :: i :: A) : z a = 0 := by
      rw [List.mem_cons,not_or] at ha
      exact p.emptyW a ((p.outside a ha.2).resolve_left ha.1)
    have := Compact.supported nd off
    rw [p.sh.st.hz.2,List.map_cons,List.sum_cons,p.oneJ] at this
    have := (cross_cut cr).cap
    omega
  have := mass_other_sum (x := z) (c := c) (U := Y) (fun a _ => p.sh.st.hz.1 a)
  have := p.oneY
  have := p.sh.pre.pass
  omega

end Corner

#print axioms Corner.toSupport

end Transfers.Dimension
