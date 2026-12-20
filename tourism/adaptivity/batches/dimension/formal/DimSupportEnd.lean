import DimNext

/-!
# The last symmetric block

Exactly k positions have the minimum capacity of Y. An internal move
changes the vote. If all but one of this class have been asked, the
independent move from i to the larger position of Y remains available.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem class_sizes (mn : Lowest c Y w) :
    (level c w Y).length + 1 = k ∧ (unequal c w Y).length = 1 ∧
    (level c w (O ++ Y)).length = k := by
  obtain ⟨b,bo,cb,unit⟩ := p.has_equal mn
  have pos := List.length_pos_of_mem (mem_level.mpr ⟨bo,cb⟩)
  have gap (a) (ha : a ∈ unequal c w Y) : c w + 2 ≤ c a := by
    obtain ⟨ay,ne⟩ := mem_unequal.mp ha
    have := p.no_next mn ay
    have := mn.low a ay
    omega
  have small := p.forced_limit (p.dominance mn) (unequal_nd c w p.ynd)
    (fun {_} h => (mem_unequal.mp h).1) gap
  have := p.level_bound mn
  have := p.ys
  have := level_count c w Y
  have := level_append c w O Y
  omega

theorem impossible : False := by
  obtain ⟨w,mn⟩ := lowest c (Y := Y) (by rw [p.ys]; have := p.short; omega)
  obtain ⟨ny,nu,len⟩ := p.class_sizes mn
  obtain ⟨b,bo,cb,_⟩ := p.has_equal mn
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil (unequal c w Y)
    (by intro nil; rw [nil,List.length_nil] at nu; omega)
  obtain ⟨ty,ne⟩ := mem_unequal.mp ht
  obtain ⟨e,he,ew⟩ := untouched (Q := [w]) (level_nd c w p.ynd)
    (by rw [List.length_cons,List.length_nil]; have := p.lim.depth; have := p.short; omega)
  obtain ⟨ey,ce⟩ := mem_level.mp he
  have we : w ≠ e := fun eq => ew (by simp [eq])
  obtain ⟨x,r,two⟩ := p.shift bo mn.mem (by omega)
  obtain ⟨y,hy,flip,tr⟩ := p.strong r.live two (r.empty e ey we.symm)
  let V := level c w (O ++ Y)
  have nd : V.Nodup := level_nd c w (List.nodup_append.mp p.nd).1
  have wv : w ∈ V := mem_level.mpr ⟨List.mem_append.mpr (.inr mn.mem),rfl⟩
  have ev : e ∈ V := mem_level.mpr ⟨List.mem_append.mpr (.inr ey),ce⟩
  have same (a) (av : a ∈ V) : c a = c w := (mem_level.mp av).2
  have size : d < V.length := by unfold V; rw [len]; exact p.short
  apply block_obstruction p.ok nd wv ev we
    (constant_stable nd same r.live.feasible) (constant_stable nd same hy)
    flip tr.off size
  intro _
  have strict := p.strict mn.mem
  have ib : i ≠ b := by intro h; rw [h] at strict; omega
  have out : i ∉ b :: Y.erase w := by
    intro h
    exact p.oy p.oi (List.mem_of_mem_erase ((List.mem_cons.mp h).resolve_left ib))
  have tw : t ≠ w := fun e => ne (congrArg c e)
  have pos := Nat.lt_of_lt_of_le (p.positive i p.oi) (r.retain i p.oi ib)
  obtain ⟨z,hz,change,move⟩ := p.send r mn (by omega) out pos
    ((List.mem_erase_of_ne tw).mpr ty) (.inr (.inl strict))
  refine ⟨z,constant_stable nd same hz,change.symm,?_⟩
  intro a av
  have equal := same a av
  exact (move.off a (by intro h; rw [h] at equal; omega)
    (fun h => ne (h ▸ equal))).symm

end Support

#print axioms Support.impossible

end Transfers.Dimension
