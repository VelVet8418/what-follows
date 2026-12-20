import GapBoard

/-!
# What a passing table must look like

Write C for the first 2n+1 columns. The second witness lies in C.
The first witness contains one column outside C and n inside C.
The two witnesses partition C after the outside column is dropped.
-/

namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {x : Row m} {W : List (Fin m)} {i : Fin m}

theorem second_inside (len : W.length = s.n + 1)
    (big : s.H + 3 ≤ (W.map (other s.c x)).sum) : W ⊆ s.core := by
  intro k hk
  have cap := Batch.sum_le_const (L := W.erase k) (x := other s.c x) (t := s.n + 4)
    (fun u _ => Nat.le_trans (Nat.sub_le _ _) (s.cap u).2)
  rw [List.length_erase_of_mem hk, len, Nat.add_sub_cancel] at cap
  rw [Batch.list_mass _ hk] at big
  have small : other s.c x k ≤ s.c k := Nat.sub_le _ _
  rcases s.cover k with mem | out
  · exact mem
  have := s.capT out
  unfold H at big
  omega

/-- A passing table leaves at least one first-row unit outside C. -/
theorem core_bound (hx : s.OK x) (yes : s.Yes x) : (s.core.map x).sum ≤ s.S := by
  obtain ⟨W, nd, len, big⟩ := (s.yes_iff.mp yes).2
  have le := mass_sub nd (second_inside len (x := x) (s := s) (by omega)) (other s.c x)
  have eq := mass_other_sum (U := s.core) (c := s.c) (x := x) (fun i _ => hx.1 i)
  rw [s.massC] at eq
  omega

structure Inside (s : Board m) (x : Row m) (U : List (Fin m)) (j : Fin m) : Prop where
  nd : U.Nodup
  len : U.length = s.n
  sub : U ⊆ s.core
  out : j ∈ s.tail
  pos : 0 < x j
  high : ∀ i ∈ U, 3 ≤ x i
  off : ∀ i, i ∉ j :: U → x i = 0
  mass : x j + (U.map x).sum = s.S + 1
  small : (U.map s.c).sum ≤ s.S

/-- Every occupied column is in j :: U. The upper bound on capacity
uses the second row, not just the amount placed in the first row. -/
theorem inside (hx : s.OK x) (yes : s.Yes x) :
    ∃ U j, Inside s x U j := by
  obtain ⟨⟨X, nx, lx, bigX⟩, Y, ny, ly, bigY⟩ := s.yes_iff.mp yes
  have totalX : total x = s.S + 1 := hx.2
  have bound := core_bound hx yes
  have outside : ∃ j ∈ X, j ∉ s.core := by
    apply Classical.byContradiction
    intro none
    have sub : X ⊆ s.core := fun {j} hj => Decidable.byContradiction (fun h => none ⟨j,hj,h⟩)
    have := mass_sub nx sub x
    omega
  obtain ⟨j, hj, miss⟩ := outside
  have tail := (s.cover j).resolve_left miss
  let U := X.erase j
  have nu : U.Nodup := nx.erase j
  have len : U.length = s.n := by
    rw [show U = X.erase j from rfl, List.length_erase_of_mem hj,lx,Nat.add_sub_cancel]
  have sum : x j + (U.map x).sum = s.S + 1 := by
    rw [← Batch.list_mass x hj]
    have := Batch.subtotal_le nx x
    omega
  have off (i) (hi : i ∉ j :: U) : x i = 0 := by
    have mi : i ∉ X := fun h => hi ((List.perm_cons_erase hj).mem_iff.mp h)
    exact outside_zero nx (by omega) mi
  have small := Nat.le_trans (hx.1 j) (s.capT tail).2
  have high (i) (hi : i ∈ U) : 3 ≤ x i := by
    have le := Batch.sum_le_const (L := U.erase i) (x := x) (t := s.n + 4)
      (fun k _ => Nat.le_trans (hx.1 k) (s.cap k).2)
    rw [List.length_erase_of_mem hi, len] at le
    have := s.sizes.2
    rw [Batch.list_mass x hi] at sum
    omega
  have sub : U ⊆ s.core := by
    intro i hi
    rcases s.cover i with h | h
    · exact h
    have := s.capT h
    have := high i hi
    have := hx.1 i
    omega
  have low := mass_sub nu sub x
  have second : Y ⊆ s.core := second_inside ly (s := s) (x := x) (by omega)
  have eq := mass_other_sum (U := s.core) (c := s.c) (x := x) (fun i _ => hx.1 i)
  rw [s.massC] at eq
  -- At most one unit of the complementary row in C lies outside Y.
  have cover : s.core ⊆ U ++ Y := by
    intro i hi
    by_cases hu : i ∈ U
    · exact List.mem_append.mpr (.inl hu)
    apply List.mem_append.mpr
    right
    apply Decidable.byContradiction
    intro hy
    have incl : i :: Y ⊆ s.core := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact hi
      exact second h
    have le := mass_sub (List.nodup_cons.mpr ⟨hy,ny⟩) incl (other s.c x)
    have ij : i ≠ j := fun e => miss (e ▸ hi)
    have zero := off i (by simp [ij,hu])
    rw [List.map_cons,List.sum_cons,other,zero,Nat.sub_zero] at le
    have := (s.capC hi).1
    omega
  have disjoint (i) (hi : i ∈ U) (k) (hk : k ∈ Y) : i ≠ k := by
    rintro rfl
    have less : s.core ⊆ U.erase i ++ Y := by
      intro a ha
      by_cases ai : a = i
      · exact List.mem_append.mpr (.inr (ai.symm ▸ hk))
      exact List.mem_append.mpr ((List.mem_append.mp (cover ha)).imp_left
        (List.mem_erase_of_ne ai).mpr)
    have := s.ndC.length_le_of_subset less
    rw [s.lenC,List.length_append,List.length_erase_of_mem hi,len,ly] at this
    have := s.large
    omega
  have all_nd : (U ++ Y).Nodup := List.nodup_append.mpr ⟨nu,ny,disjoint⟩
  have all_sub : U ++ Y ⊆ s.core := by
    intro k hk
    exact (List.mem_append.mp hk).elim (fun a => sub a) (fun b => second b)
  have lim := mass_sub all_nd all_sub s.c
  rw [List.map_append,List.sum_append,s.massC] at lim
  have le := mass_sum_le (U := Y) (x := other s.c x) (y := s.c)
    (fun i _ => Nat.sub_le _ _)
  exact ⟨U,j,nu,len,sub,tail,by omega,high,off,sum,by omega⟩

#print axioms core_bound
#print axioms inside

end Transfers.Gap.Board
