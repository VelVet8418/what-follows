import TotalPositive

/-!
# The last possible ordinary position after an all-zero first reply

Among ordinary positions that can still hold at least two units in a
passing row, choose one with minimum capacity. Include ties in the
ordinary list O. The lower-bound inputs used to pay for O need not
have given the observed replies.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {g : Game m} {d : Core g} {w : Cut d} {x : Row m}
  {i j : Fin m}

def Silent (I : List (Fin m)) (x : Row m) := ∀ i ∈ I, x i = 0

theorem Silent.agree {I : List (Fin m)} {y : Row m} (zero : Silent I x)
    (same : Agree I y x) : Silent I y :=
  fun i hi => (same i hi).trans (zero i hi)

def Cut.possible (w : Cut d) (j : Fin m) :=
  j ∉ d.C ∧ ∃ y, g.Good y ∧ Silent w.I y ∧ 2 ≤ y j

structure Boundary (w : Cut d) where
  p : Fin m
  out : p ∉ d.C
  row : Row m
  good : g.Good row
  zero : Silent w.I row
  big : 2 ≤ row p
  low : ∀ j, w.possible j → g.c p ≤ g.c j

theorem boundary_exists (pop : ∃ j, w.possible j) : Nonempty (Boundary w) := by
  classical
  let U := (List.finRange m).filter fun j => decide (w.possible j)
  have mem (j) : j ∈ U ↔ w.possible j := by simp [U]
  obtain ⟨j,hj⟩ := pop
  obtain ⟨p,hp,minimal⟩ := extreme (U := U) g.c (· ≤ ·) Nat.le_total Nat.le_trans
    ⟨j,(mem j).mpr hj⟩
  obtain ⟨out,y,good,zero,big⟩ := (mem p).mp hp
  exact ⟨p,out,y,good,zero,big,fun i hi => minimal i ((mem i).mpr hi)⟩

namespace Boundary

variable (f : Boundary w)

def O := d.tail (g.c f.p)
def u := max 2 (g.R - g.c f.p)
def E := d.C.filter fun i => decide (f.u ≤ d.u i)

theorem oe : f.p ∈ f.O := d.tail_mem.mpr ⟨f.out,Nat.le_refl _⟩
theorem emem : i ∈ f.E ↔ i ∈ d.C ∧ f.u ≤ d.u i := by simp [E]
theorem ne : f.E.Nodup := List.filter_sublist.nodup d.nd
theorem floor : 2 ≤ g.c f.p := Nat.le_trans f.big (f.good.ok.1 _)
theorem demand : 2 ≤ f.u ∧ f.u + 2 ≤ g.R ∧ g.R - f.u ≤ g.c f.p := by
  have := f.floor
  have := w.high
  unfold u
  omega

theorem cover (fit : g.k + 1 + f.O.length ≤ g.D + g.k/2) (zero : Silent w.I x) :
    g.Finish w.I x := by
  apply d.extend (U := d.C ++ f.O) w.nd (d.nct _)
    (fun _ h => List.mem_append.mpr (.inl (w.sub h)))
    (by rw [List.length_append,d.len]; exact fit)
    (fun _ h => List.mem_append.mpr (.inl h)) (by have := w.high; omega)
  intro y good same j miss
  rw [List.mem_append,not_or] at miss
  apply Nat.le_of_not_gt
  intro h
  have pos : w.possible j := ⟨miss.1,y,good,zero.agree same,h⟩
  exact miss.2 (d.tail_mem.mpr ⟨miss.1,f.low j pos⟩)

theorem lower (pop : ∃ i, i ∈ f.E) : f.E.length + f.O.length ≤ g.D := by
  have ⟨small,high,fit⟩ := f.demand
  exact d.cross_cost f.ne (fun _ h => (f.emem.mp h).1) pop ⟨_,f.oe⟩ small
    (e := g.R - f.u) (by omega) (by omega) (fun _ h => (f.emem.mp h).2) fit

theorem subset (small : f.E.length ≤ w.I.length) : f.E ⊆ w.I := by
  intro j hj
  apply Decidable.byContradiction
  intro miss
  obtain ⟨cj,uj⟩ := f.emem.mp hj
  have sub : j :: w.I ⊆ f.E := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hj
    exact f.emem.mpr ⟨w.sub hi,Nat.le_trans uj (w.dom i hi _ cj miss)⟩
  have := (List.nodup_cons.mpr ⟨miss,w.nd⟩).length_le_of_subset sub
  rw [List.length_cons] at this
  omega

/-- When u exceeds two the original passing row has an ordinary
partner for p. This also bounds the largest ordinary capacity. -/
theorem partner (sub : f.E ⊆ w.I) (large : 2 < f.u) :
    ∃ j, j ∉ d.C ∧ f.u ≤ g.c j := by
  have fit := f.good.ok.1 f.p
  have p := f.big
  have demand := large
  unfold u at demand
  obtain ⟨j,_,pos,sum,_⟩ := f.good.support (i := f.p) (by omega) (by omega)
  have need : f.u ≤ f.row j := by unfold u; omega
  refine ⟨j,?_,Nat.le_trans need (f.good.ok.1 j)⟩
  intro core
  have seen := sub (f.emem.mpr ⟨core,Nat.le_trans need (d.bound f.good j)⟩)
  have := f.zero j seen
  omega

theorem capped (sub : f.E ⊆ w.I) : f.u ≤ d.b := by
  by_cases large : 2 < f.u
  · obtain ⟨j,miss,le⟩ := f.partner sub large
    exact Nat.le_trans le (d.low j miss)
  have lower : 2 ≤ d.b := Nat.le_trans f.floor (d.low f.p f.out)
  omega

theorem sees_y (sub : f.E ⊆ w.I) : d.Y ⊆ f.E :=
  fun _ h => f.emem.mpr ⟨(d.ymem.mp h).1,Nat.le_trans (f.capped sub) (d.low_y h)⟩

theorem slack (sub : f.E ⊆ w.I) : d.s < f.u := by
  apply Nat.lt_of_not_ge
  intro le
  have incl : d.C ⊆ f.E := by
    intro j hj
    rcases d.split hj with hx | hy
    · exact f.emem.mpr ⟨hj,by rw [d.ux hx]; exact le⟩
    exact f.sees_y sub hy
  have := d.nd.length_le_of_subset incl
  have := f.ne.length_le_of_subset sub
  have := w.len
  have := d.len
  have := g.rank
  omega

#print axioms lower
#print axioms partner
#print axioms slack

end Boundary
end Transfers.ExactTotal
