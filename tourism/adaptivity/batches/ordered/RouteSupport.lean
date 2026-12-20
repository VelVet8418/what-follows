import RouteBoard

/-!
# Why a successful input selects a route

The two target counts exceed the capacity of the largest s+k columns.
A successful pair of witnesses cannot overlap or contain an unused
first-row position. All but one of the first positions must be high.
-/
namespace Transfers.OrderedGap.Board
open Gap
variable {m : Nat} {d : Board m} {x : Row m}
  {X Y W : List (Fin m)} {j : Fin m}

theorem at_core (nd : W.Nodup) (len : W.length ≤ d.s + d.k) :
    (W.map d.c).sum ≤ d.S + d.V := by
  have tail (i) (hi : i ∉ d.core) : d.c i ≤ 3 :=
    d.offH (fun h => hi (List.mem_append.mpr (.inl h)))
  exact Nat.le_trans (top_bound d.ndC (fun i hi => d.cent hi) tail nd
    (by rw [d.lenC]; exact len)) (Nat.le_of_eq d.balance)

theorem one_extra (nd : W.Nodup) (len : W.length = d.s + d.k + 1) :
    (W.map d.c).sum ≤ d.S + d.V + 2 := by
  obtain ⟨u,hu⟩ := d.someO
  have ut : u ∈ d.outside := List.mem_append.mpr (.inl hu)
  have nc := List.nodup_cons.mpr ⟨d.tc ut,d.ndC⟩
  have low (i) (hi : i ∈ u :: d.core) : 2 ≤ d.c i := by
    rcases List.mem_cons.mp hi with rfl | h
    · rw [d.co i hu]; omega
    · have := d.cent h; omega
  have hi (i) (off : i ∉ u :: d.core) : d.c i ≤ 2 := by
    have miss : i ∉ d.core := fun h => off (List.mem_cons_of_mem _ h)
    exact (d.small ((d.cover i).resolve_left miss)).2
  have := top_sum_le nc low hi nd (by rw [List.length_cons,d.lenC,len])
  have balance : (d.core.map d.c).sum = d.S + d.V := d.balance
  rw [List.map_cons,List.sum_cons,balance,d.co _ hu] at this
  omega

/-- A positive first witness lies entirely outside the second witness. -/
theorem disjoint (hx : d.OK x) (nx : X.Nodup) (lx : X.length = d.s + 1)
    (off : ∀ i, i ∉ X → x i = 0) (ny : Y.Nodup) (ly : Y.length = d.k)
    (large : d.V ≤ (Y.map (other d.c x)).sum) (i) (hi : i ∈ X) :
    0 < x i ∧ i ∉ Y := by
  by_cases good : 0 < x i ∧ i ∉ Y
  · exact good
  let U := (X.erase i).filter (fun k => decide (k ∉ Y))
  have nu : U.Nodup := List.filter_sublist.nodup (nx.erase i)
  have sep (a) (ha : a ∈ U) (b) (hb : b ∈ Y) : a ≠ b := by
    have := of_decide_eq_true (List.mem_filter.mp ha).2
    exact fun eq => this (eq.symm ▸ hb)
  have nd : (U ++ Y).Nodup := List.nodup_append.mpr ⟨nu,ny,sep⟩
  have len : (U ++ Y).length ≤ d.s + d.k := by
    have size : U.length ≤ (X.erase i).length := List.length_filter_le _ _
    rw [List.length_erase_of_mem hi,lx] at size
    rw [List.length_append,ly]
    omega
  have flat (a) (miss : a ∉ U ++ Y) : x a = 0 := by
    rw [List.mem_append,not_or] at miss
    by_cases ai : a = i
    · subst a
      exact Nat.eq_zero_of_not_pos (fun pos => good ⟨pos,miss.2⟩)
    apply off
    exact fun h => miss.1 (List.mem_filter.mpr
      ⟨(List.mem_erase_of_ne ai).mpr h,decide_eq_true miss.2⟩)
  have sum := Batch.total_supported nd flat
  rw [hx.2,R] at sum
  have cap := at_core (d := d) nd len
  have row := mass_other_sum (U := U ++ Y) (x := x) (c := d.c) (fun i _ => hx.1 i)
  have inc : Y ⊆ U ++ Y := fun _ h => List.mem_append.mpr (.inr h)
  have le := mass_sub ny inc (other d.c x)
  omega

structure Shape (d : Board m) (x : Row m) (P : List (Fin m)) (j : Fin m) : Prop where
  route : d.Route P
  out : j ∉ d.H
  pos : 0 < x j
  high : ∀ i ∈ P, 0 < x i
  off : ∀ i, i ∉ j :: P → x i = 0
  sum : x j + (P.map x).sum = d.S + 1
  restrict : j ∈ d.Z → d.Primary P

theorem shape (hx : d.OK x) (yes : d.Yes x) : ∃ P j, Shape d x P j := by
  obtain ⟨⟨X,nx,lx,big⟩,Y,ny,ly,huge⟩ := d.yes_iff.mp yes
  have tot : total x = d.S + 1 := hx.2
  have off (i) (miss : i ∉ X) : x i = 0 := outside_zero nx (by omega) miss
  have large : d.V ≤ (Y.map (other d.c x)).sum := by omega
  have both := disjoint hx nx lx off ny ly large
  have ycap := mass_sum_le (x := other d.c x) (y := d.c) (U := Y)
    (fun _ _ => Nat.sub_le _ _)
  have separate (i) (hi : i ∈ X) (k) (hk : k ∈ Y) : i ≠ k :=
    fun eq => (both i hi).2 (eq.symm ▸ hk)
  have union : (X ++ Y).Nodup := List.nodup_append.mpr ⟨nx,ny,separate⟩
  have lim := one_extra (d := d) union (by rw [List.length_append,lx,ly]; omega)
  rw [List.map_append,List.sum_append] at lim
  have outside : ∃ j ∈ X, j ∉ d.H := by
    apply Classical.byContradiction
    intro none
    have sub : X ⊆ d.H := fun {j} hj => Decidable.byContradiction fun h => none ⟨j,hj,h⟩
    have := d.many X nx lx sub
    omega
  obtain ⟨j,hj,miss⟩ := outside
  let P := X.erase j
  have np : P.Nodup := nx.erase j
  have len : P.length = d.s := by
    unfold P
    rw [List.length_erase_of_mem hj,lx,Nat.add_sub_cancel]
  have full : x j + (P.map x).sum = d.S + 1 := by
    rw [← Batch.list_mass x hj]
    have := Batch.subtotal_le nx x
    omega
  have fit := mass_sum_le (x := x) (y := d.c) (U := P) (fun i _ => hx.1 i)
  have low := d.offH miss
  have jcap := hx.1 j
  have sub : P ⊆ d.H := by
    intro a ha
    apply Decidable.byContradiction
    intro out
    have small := d.few (P.erase a) (np.erase _) (by rw [List.length_erase_of_mem ha,len])
    have := d.offH out
    rw [Batch.list_mass d.c ha] at fit
    omega
  have nd : (P ++ Y).Nodup := List.nodup_append.mpr
    ⟨np,ny,fun i h => separate i (List.mem_of_mem_erase h)⟩
  have bound := at_core (d := d) nd (by simp [len,ly])
  rw [List.map_append,List.sum_append] at bound
  have select := d.isolated P np len sub
  have level : (P.map d.c).sum + 1 = d.S ∨ (P.map d.c).sum = d.S := by omega
  refine ⟨P,j,⟨np,len,sub,level⟩,miss,(both j hj).1,
    fun i h => (both i (List.mem_of_mem_erase h)).1,?_,full,?_⟩
  · exact fun i h => off i fun hi => h ((List.perm_cons_erase hj).mem_iff.mp hi)
  · intro z
    have eq : (X.map d.c).sum = d.c j + (P.map d.c).sum := Batch.list_mass d.c hj
    have := d.cz j z
    unfold Primary
    omega

#print axioms at_core
#print axioms one_extra
#print axioms disjoint
#print axioms shape

end Transfers.OrderedGap.Board
