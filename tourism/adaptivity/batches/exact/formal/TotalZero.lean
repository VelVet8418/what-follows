import TotalBoundary

/-!
# Paying for a second list on the zero branch

A heavy position in X and the boundary position p can belong to
different passing rows. Use a maximum-capacity ordinary position to
obtain both capacity bounds before constructing the lower-bound family.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {g : Game m} {d : Core g} {w : Cut d} {x y : Row m}
  {i j : Fin m}

namespace Boundary

variable (f : Boundary w)

/-- The other positive cannot also be in the mandatory set X. -/
private theorem outside_partner (sub : f.E ⊆ w.I) (h : g.Good y)
    (silent : Silent w.I y) (hx : i ∈ d.X) (big : 2 ≤ y i) :
    2 ≤ d.s ∧ ∃ l, l ∉ d.C ∧ g.R - d.s ≤ g.c l := by
  have hi := d.bound h i
  rw [d.ux hx] at hi
  have slack := f.slack sub
  have := f.demand
  obtain ⟨l,ne,pos,sum,_⟩ := h.support (i := i) (by omega) (by omega)
  have := h.ok.1 l
  refine ⟨by omega,l,?_,by omega⟩
  intro core
  rcases d.split core with inx | iny
  · have := d.not_both h hx inx ne sum
    omega
  have := silent l (sub (f.sees_y sub iny))
  omega

private theorem heavy (sub : f.E ⊆ w.I) (h : g.Good y)
    (silent : Silent w.I y) (hx : i ∈ d.X) (big : 2 ≤ y i) :
    g.k + 1 + f.O.length ≤ g.D := by
  obtain ⟨two,l,out,cap⟩ := f.outside_partner sub h silent hx big
  have slack := f.slack sub
  have large : 2 < f.u := by omega
  obtain ⟨r,ro,rc⟩ := f.partner sub large
  have eq : f.u = g.R - g.c f.p := by unfold u at *; omega
  have pc := f.floor
  have lt : g.c f.p < g.c l := by omega
  have hl : l ∈ f.O := d.tail_mem.mpr ⟨out,by omega⟩
  obtain ⟨z,hz,maximal⟩ := extreme (U := f.O) g.c (fun a b => b ≤ a)
    (fun _ _ => Nat.le_total _ _) (fun le lt => Nat.le_trans lt le) ⟨l,hl⟩
  have zo := (d.tail_mem.mp hz).1
  have zl := maximal _ hl
  have zr : f.u ≤ g.c z := by
    by_cases hi : g.c f.p ≤ g.c r
    · exact Nat.le_trans rc (maximal r (d.tail_mem.mpr ⟨ro,hi⟩))
    omega
  let e := max 2 (g.R - g.c z)
  have bounds : 2 ≤ e ∧ e ≤ d.s ∧ e ≤ g.c f.p ∧ 2 ≤ g.R-e ∧ g.R-e ≤ g.c z := by
    unfold e
    have := w.high
    omega
  have allow (j) (hj : j ∈ d.C ++ f.O) : e ≤ d.u j := by
    rcases List.mem_append.mp hj with core | ordinary
    · rcases d.split core with inx | iny
      · rw [d.ux inx]; omega
      exact Nat.le_trans bounds.2.2.1 (Nat.le_trans (d.low f.p f.out) (d.low_y iny))
    obtain ⟨o,le⟩ := d.tail_mem.mp ordinary
    rw [d.ordinary o]
    omega
  have cost := (d.inside_cost (d.nct (g.c f.p)) zo (List.mem_append.mpr (.inr hz))
    (List.mem_append.mpr (.inl d.mem)) (a := g.R-e) (by omega) bounds.1 (by omega)
    (by omega) allow).2 (by omega)
  rw [List.length_append,d.len] at cost
  exact cost

theorem finish (nonexceptional : ∀ i, i ∈ d.tail (g.R-1) → 1 ≤ d.s)
    (zero : Silent w.I x) (f : Boundary w) : g.Finish w.I x := by
  by_cases small : f.E.length ≤ w.I.length
  · have sub := f.subset small
    have point := f.sees_y sub d.point
    have lower := f.lower ⟨d.p,point⟩
    by_cases existsBig : ∃ y, g.Good y ∧ Silent w.I y ∧ ∃ i ∈ d.X, 2 ≤ y i
    · obtain ⟨y,h,quiet,i,hx,big⟩ := existsBig
      exact f.cover (Nat.le_trans (f.heavy sub h quiet hx big) (Nat.le_add_right _ _)) zero
    have high := w.high
    have len := w.len
    have := List.length_pos_of_mem point
    apply Game.hidden (Q := f.O) (by omega) (by omega)
    · intro y hy ay j miss
      rw [List.mem_append,not_or] at miss
      apply Nat.le_of_not_gt
      intro big
      have quiet := zero.agree ay
      by_cases core : j ∈ d.C
      · rcases d.split core with inx | iny
        · exact existsBig ⟨y,hy,quiet,j,inx,big⟩
        exact miss.1 (sub (f.sees_y sub iny))
      exact miss.2 (d.tail_mem.mpr ⟨core,f.low j ⟨core,y,hy,quiet,big⟩⟩)
    intro y hy ay i hi mass j miss
    have absent : i ∉ w.I := by
      intro seen
      have := zero.agree ay i seen
      omega
    have out := (d.tail_mem.mp ((List.mem_append.mp hi).resolve_left absent)).1
    have cap := hy.ok.1 i
    have slack := nonexceptional i (d.tail_mem.mpr ⟨out,by omega⟩)
    exact d.free_unit (y := y) out cap mass slack (fun e => miss (e ▸ hi))
  have len := w.len
  have pop := List.exists_mem_of_ne_nil f.E (List.ne_nil_of_length_pos (by omega))
  have := f.lower pop
  exact f.cover (by omega) zero

end Boundary

theorem Cut.strategy (w : Cut d) (nonexceptional : ∀ i, i ∈ d.tail (g.R-1) → 1 ≤ d.s) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  apply Game.plan w.I w.fits
  intro x h
  by_cases some : ∃ i ∈ w.I, 0 < x i
  · obtain ⟨i,hi,pos⟩ := some
    exact w.positive h hi pos
  have zero : Silent w.I x := fun i hi => Nat.eq_zero_of_not_pos fun p => some ⟨i,hi,p⟩
  by_cases pop : ∃ j, w.possible j
  · obtain ⟨f⟩ := boundary_exists pop
    exact f.finish nonexceptional zero
  apply d.extend w.nd d.nd w.sub (d.ask_within w.deep) (fun _ h => h) (by have := w.high; omega)
  intro y good same j out
  exact Nat.le_of_not_gt fun big => pop ⟨j,out,y,good,zero.agree same,big⟩

#print axioms Boundary.finish
#print axioms Cut.strategy

end Transfers.ExactTotal
