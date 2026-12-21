import GatesOuter

/-!
# What can be concluded after seeing part of a passing row?
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}

/-- A first witness carrying the total leaves each disjoint
capacity unchanged for a second witness. -/
theorem enough (hx : s.OK x) (nx : X.Nodup) (lx : X.length = s.n + 1)
    (mass : (X.map x).sum = s.R) (ny : Y.Nodup) (ly : Y.length = s.n + 1)
    (apart : ∀ i ∈ Y, i ∉ X) (cap : s.S + 2 ≤ (Y.map s.c).sum) : s.Yes x := by
  have keep (i) (hi : i ∈ Y) : other s.c x i = s.c i := by
    have z := outside_zero nx (Nat.le_of_eq (hx.2.trans mass.symm)) (apart i hi)
    simp [other,z]
  apply s.yes_iff.mpr
  refine ⟨⟨X,nx,lx,?_⟩,⟨Y,ny,ly,?_⟩⟩
  · rw [mass,R]; omega
  rw [List.map_congr_left keep]
  omega

theorem passA (hx : s.OK x) (hj : j ∈ s.tail)
    (sum : x j + (s.A.map x).sum = s.R) : s.Yes x := by
  refine enough hx (List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩)
    (by rw [List.length_cons,s.lenA]) sum s.ndP s.lenP ?_ (Nat.le_of_eq s.massP.symm)
  intro i hi mem
  rcases List.mem_cons.mp mem with rfl | a
  · exact s.tp hj hi
  exact s.ap a hi

def Forces (s : Board m) (x : Row m) (Q : List (Fin m)) :=
  ∀ y, s.OK y → Agree Q x y → s.Yes y

theorem same_row (hx : s.OK x) (hy : s.OK y) (nd : X.Nodup)
    (full : (X.map x).sum = s.R) (agree : Agree X x y) : x = y := by
  have sum : (X.map y).sum = s.R := by rw [← List.map_congr_left agree,full]
  funext i
  by_cases mem : i ∈ X
  · exact agree i mem
  exact (outside_zero nd (Nat.le_of_eq (hx.2.trans full.symm)) mem).trans
    (outside_zero nd (Nat.le_of_eq (hy.2.trans sum.symm)) mem).symm

theorem force_full (hx : s.OK x) (yes : s.Yes x) (nd : X.Nodup)
    (full : (X.map x).sum = s.R) (sub : X ⊆ Q) : s.Forces x Q := by
  intro y hy agree
  rwa [← same_row hx hy nd full (fun i hi => agree i (sub hi))]

theorem forceA (hx : s.OK x) (yes : s.Yes x) (z : s.OuterA x)
    (a : s.A ⊆ Q) (o : s.O ⊆ Q) (gap : (s.A.map x).sum + 1 = s.S) :
    s.Forces x Q := by
  obtain ⟨_,j,hj,_,eq⟩ := z
  unfold R at eq
  have jo : j ∈ s.O := by
    rcases s.in_tail.mp hj with h | h
    · exact h
    have := s.cl _ h
    have := hx.1 j
    omega
  exact force_full hx yes (List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩) eq
    (List.cons_subset.mpr ⟨o jo,a⟩)

theorem forceB (hx : s.OK x) (yes : s.Yes x) (z : s.OuterB x)
    (p : s.side ⊆ Q) (o : s.O ⊆ Q) : s.Forces x Q := by
  obtain ⟨_,_,mass,j,hj,two⟩ := z
  apply force_full hx yes (List.nodup_cons.mpr ⟨s.tp (s.in_tail.mpr (.inl hj)),s.ndP⟩)
    _ (List.cons_subset.mpr ⟨o hj,p⟩)
  rw [List.map_cons,List.sum_cons,two]
  omega

/-- A lone unit outside the core may be anywhere in the tail. -/
theorem lone (hy : s.OK y) (fill : (s.A.map y).sum = s.S)
    (empty : (s.side.map y).sum = 0) : s.Yes y := by
  have one := s.total_sum y
  rw [hy.2,R,s.core_sum,fill,empty] at one
  have exists_pos : ∃ j ∈ s.tail, 0 < y j := by
    apply Classical.byContradiction
    intro h
    have flat (j) (hj : j ∈ s.tail) : y j = 0 := Nat.eq_zero_of_not_pos
      (fun pos => h ⟨j,hj,pos⟩)
    rw [mass_const flat,Nat.mul_zero] at one
    omega
  obtain ⟨j,hj,pos⟩ := exists_pos
  have := Batch.cell_le_mass y hj
  apply passA hy hj
  unfold R
  omega

theorem force_lone (hx : s.OK x) (z : s.OuterA x) (core : s.core ⊆ Q)
    (rest : (s.A.map x).sum + 1 ≠ s.S) : s.Forces x Q := by
  obtain ⟨zero,j,hj,pos,mass⟩ := z
  have := Nat.le_trans (hx.1 j) (s.capT hj).2
  unfold R at mass
  intro y hy same
  have a : Agree s.A x y := fun i hi => same i (core (s.split.mpr (.inr hi)))
  have p : Agree s.side x y := fun i hi => same i (core (s.split.mpr (.inl hi)))
  apply lone hy
  · rw [← List.map_congr_left a]; omega
  rw [← List.map_congr_left p,zero]

theorem core_sub (a : s.A ⊆ Q) (p : s.side ⊆ Q) : s.core ⊆ Q := by
  intro i hi
  exact (s.split.mp hi).elim (fun h => p h) (fun h => a h)

theorem side_sub (b : s.B ⊆ Q) (g : s.G ⊆ Q) : s.side ⊆ Q := by
  intro i hi
  exact (s.in_side.mp hi).elim (fun h => b h) (fun h => g h)

theorem fixed_upper (s : Board m) : Sufficient s.c s.R s.answer s.active := by
  have C : s.core ⊆ s.active := fun _ h => List.mem_append.mpr (.inl h)
  have P : s.side ⊆ s.active := fun _ h => C (s.split.mpr (.inl h))
  have A : s.A ⊆ s.active := fun _ h => C (s.split.mpr (.inr h))
  have O : s.O ⊆ s.active := fun _ h => List.mem_append.mpr (.inr h)
  have ok (x) (hx : s.OK x) (yes : s.Yes x) : s.Forces x s.active := by
    rcases shape hx yes with a | b | z
    · by_cases gap : (s.A.map x).sum + 1 = s.S
      · exact forceA hx yes a A O gap
      exact force_lone hx a C gap
    · exact forceB hx yes b P O
    exact force_full hx yes s.ndC z.1 C
  intro x y hx hy same
  rw [Bool.eq_iff_iff]
  exact ⟨fun h => ok x hx h y hy same,fun h => ok y hy h x hx (fun i hi => (same i hi).symm)⟩

#print axioms passA
#print axioms force_lone
#print axioms fixed_upper

end Transfers.Gates.Board
