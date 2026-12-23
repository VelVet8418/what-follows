import TotalTight

/-!
# Three units in the first row

A passing input must contain a two or a three. With slack one only
Y and the ordinary positions of capacity at least two can hold it.
-/
namespace Transfers.ExactTotal.Core

variable {m : Nat} {g : Game m} (d : Core g) {z : Fin m}

private theorem small_y (three : g.R = 3) (one : d.s = 1)
    (short : d.Y.length ≤ g.k/2 + 1)
    (fits : d.Y.length + (d.tail 2).length ≤ g.D + g.k/2) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  have fit : d.Y.length ≤ g.D + g.k/2 := by omega
  apply Game.plan d.Y fit
  intro x good
  by_cases big : ∃ i ∈ d.Y, 2 ≤ x i
  · obtain ⟨i,hi,h⟩ := big
    rcases Game.split_reply good fit hi (by omega) with done | ⟨_,r⟩
    · exact done
    exact r.large_first short h
  apply Game.hidden (by omega) fits
  · intro y hy _ j miss
    by_cases hc : j ∈ d.C
    · have hx := (d.split hc).resolve_right (fun h => miss (List.mem_append.mpr (.inl h)))
      have le := d.bound hy j
      rw [d.ux hx,one] at le
      exact le
    have no : ¬ 2 ≤ g.c j := fun h => miss (List.mem_append.mpr (.inr (d.tail_mem.mpr ⟨hc,h⟩)))
    have := hy.ok.1 j
    omega
  intro y hy same i hi sum j hj
  have notY : i ∉ d.Y := by
    intro h
    exact big ⟨i,h,by rw [← same i h]; omega⟩
  have out := (d.tail_mem.mp ((List.mem_append.mp hi).resolve_left notY)).1
  exact d.free_unit (y := y) out (hy.ok.1 i) sum (by omega) (fun e => hj (e ▸ hi))

theorem three (eq : g.R = 3) (pop : ∃ z, z ∈ d.tail 2) (slack : 1 ≤ d.s) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  obtain ⟨z,hz⟩ := pop
  obtain ⟨out,cap⟩ := d.tail_mem.mp hz
  have floor : 2 ≤ d.b := Nat.le_trans cap (d.low z out)
  have rank := g.rank
  have tail (i) (hi : i ∈ d.tail 2) : 2 ≤ d.u i := by
    rw [d.ordinary (d.tail_mem.mp hi).1]
    exact (d.tail_mem.mp hi).2
  by_cases more : 2 ≤ d.s
  · have allow (i) (hi : i ∈ d.C ++ d.tail 2) : 2 ≤ d.u i := by
      rcases List.mem_append.mp hi with h | h
      · rcases d.split h with hx | hy
        · rw [d.ux hx]; exact more
        exact Nat.le_trans floor (d.low_y hy)
      exact tail _ h
    have cost := (d.inside_cost (d.nct 2) out (List.mem_append.mpr (.inr hz))
      (List.mem_append.mpr (.inl d.mem)) (a := 1) (by decide) (Nat.le_refl 2)
      (by omega) (by omega) allow).1
    rw [List.length_append,d.len] at cost
    exact d.ask_large (by omega)
  have allow (i) (hi : i ∈ d.Y ++ d.tail 2) : 2 ≤ d.u i := by
    rcases List.mem_append.mp hi with h | h
    · exact Nat.le_trans floor (d.low_y h)
    exact tail _ h
  have point : d.p ∈ d.Y ++ d.tail 2 := List.mem_append.mpr (.inl d.point)
  have cost := (d.inside_cost (d.nyt 2) out (List.mem_append.mpr (.inr hz))
    point (a := 1) (by decide) (Nat.le_refl 2) (by omega) (by omega) allow).1
  rw [List.length_append] at cost
  by_cases small : d.Y.length ≤ g.k/2 + 1
  · exact d.small_y eq (by omega) small (by omega)
  by_cases unit : ∃ l, l ∉ d.C ++ d.tail 2
  · obtain ⟨l,hole⟩ := unit
    rw [List.mem_append,not_or] at hole
    have absent : l ∉ d.Y ++ d.tail 2 := by
      rw [List.mem_append,not_or]
      exact ⟨fun h => hole.1 (d.ymem.mp h).1,hole.2⟩
    have pay := d.alone_cost (d.nyt 2) hole.1 absent ⟨_,point⟩
      (Nat.lt_succ_self 0) (Nat.le_refl 2) (by omega) (g.pos l) allow
    rw [List.length_append] at pay
    exact d.ask_large (by omega)
  have covered : List.finRange m ⊆ d.C ++ d.tail 2 :=
    fun i _ => Decidable.byContradiction fun no => unit ⟨i,no⟩
  have len := (List.nodup_finRange m).length_le_of_subset covered
  rw [List.length_finRange,List.length_append,d.len] at len
  exact ask_all_but_one (by have := g.room; omega) (by omega)

#print axioms three

end Transfers.ExactTotal.Core
