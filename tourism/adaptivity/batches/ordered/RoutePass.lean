import RouteSupport

/-!
# Sufficient conditions on one route

A route and a single lower column account for the whole row. If the
lower column costs three, exchange it for a column of capacity two in
the second witness. In the full regular case the last unit need not
be located at all.
-/
namespace Transfers.OrderedGap.Board
open Gap
variable {m : Nat} {d : Board m} {x : Row m}
  {P : List (Fin m)} {j : Fin m}

theorem Route.core (r : d.Route P) : P ⊆ d.core :=
  fun _ h => List.mem_append.mpr (.inl (r.sub h))

theorem Shape.support (z : Shape d x P j) (i) (hi : i ∈ d.H) :
    i ∈ P ↔ 0 < x i := by
  refine ⟨z.high i,fun pos => Decidable.byContradiction fun miss => ?_⟩
  have ne : i ≠ j := fun eq => z.out (eq ▸ hi)
  exact Nat.ne_of_gt pos (z.off i (by simp [ne,miss]))

/-- The second witness can omit both the route and the lower column. -/
theorem witness (r : d.Route P) (low : j ∉ d.H) (qual : j ∈ d.Z → d.Primary P) :
    ∃ Y : List (Fin m), Y.Nodup ∧ Y.length = d.k ∧
      (∀ i ∈ Y, i ∉ j :: P) ∧ d.V ≤ (Y.map d.c).sum := by
  obtain ⟨W,nw,mem,len,mass⟩ := complement d.ndC r.nd r.core
  have size : W.length = d.k := by rw [d.lenC,r.len] at len; omega
  have eq : (W.map d.c).sum + (P.map d.c).sum = d.S + d.V := (mass d.c).trans d.balance
  by_cases hit : j ∈ d.core
  · have jp : j ∉ P := fun h => low (r.sub h)
    have jw := (mem j).mpr ⟨hit,jp⟩
    have z := (List.mem_append.mp hit).resolve_left low
    have primary := qual z
    unfold Primary at primary
    obtain ⟨u,hu⟩ := d.someO
    have ut : u ∈ d.outside := List.mem_append.mpr (.inl hu)
    have uw : u ∉ W.erase j := fun h => d.tc ut ((mem u).mp (List.mem_of_mem_erase h)).1
    refine ⟨u :: W.erase j,List.nodup_cons.mpr ⟨uw,nw.erase _⟩,?_,?_,?_⟩
    · rw [List.length_cons,List.length_erase_of_mem jw,size]
      have := d.first
      have := d.second
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · have ne : i ≠ j := fun e => d.tc ut (e.symm ▸ hit)
        have out : i ∉ P := fun t => d.tc ut (r.core t)
        simp [ne,out]
      have ⟨ne,iw⟩ := nw.mem_erase_iff.mp h
      simp [ne,((mem i).mp iw).2]
    · rw [List.map_cons,List.sum_cons,d.co _ hu]
      rw [Batch.list_mass _ jw,d.cz _ z] at eq
      omega
  refine ⟨W,nw,size,?_,?_⟩
  · intro i hi
    obtain ⟨ic,ip⟩ := (mem i).mp hi
    have ne : i ≠ j := fun e => hit (e ▸ ic)
    simp [ne,ip]
  · have := r.level
    omega

theorem pass (hx : d.OK x) (r : d.Route P) (low : j ∉ d.H)
    (qual : j ∈ d.Z → d.Primary P) (sum : x j + (P.map x).sum = d.S + 1) : d.Yes x := by
  have nd := List.nodup_cons.mpr ⟨show j ∉ P from fun h => low (r.sub h),r.nd⟩
  have full : ((j :: P).map x).sum = d.S + 1 := sum
  obtain ⟨Y,ny,len,off,big⟩ := witness r low qual
  have keep (i) (hi : i ∈ Y) : other d.c x i = d.c i := by
    have zero := outside_zero nd (Nat.le_of_eq (hx.2.trans full.symm)) (off i hi)
    simp [other,zero]
  apply d.yes_iff.mpr
  refine ⟨⟨j :: P,nd,by rw [List.length_cons,r.len],?_⟩,Y,ny,len,?_⟩
  · rw [full]
    omega
  · rw [List.map_congr_left keep]
    omega

/-- The remaining mass is one unit, somewhere outside the core. -/
theorem pass_full (hx : d.OK x) (r : d.Route P)
    (paid : (P.map x).sum = d.S) (corePaid : (d.core.map x).sum = d.S) : d.Yes x := by
  have existsTip : ∃ j ∈ d.outside, 0 < x j := by
    apply Classical.byContradiction
    intro none
    have zero (j) (miss : j ∉ d.core) : x j = 0 :=
      Nat.eq_zero_of_not_pos fun pos => none ⟨j,(d.cover j).resolve_left miss,pos⟩
    have := Batch.total_supported d.ndC zero
    rw [hx.2,R,corePaid] at this
    omega
  obtain ⟨j,hj,pos⟩ := existsTip
  have jp : j ∉ P := fun h => d.tc hj (r.core h)
  have bound := Batch.subtotal_le (List.nodup_cons.mpr ⟨jp,r.nd⟩) x
  rw [List.map_cons,List.sum_cons,hx.2,R] at bound
  exact pass hx r (d.notH hj) (fun z => False.elim (d.tc hj (List.mem_append.mpr (.inr z))))
    (by omega)

#print axioms Shape.support
#print axioms witness
#print axioms pass
#print axioms pass_full

end Transfers.OrderedGap.Board
