import TotalCore

/-!
# When unasked positions can carry only units on success

One known positive leaves room for at most one further positive on a
passing input. If this is a unit, all its still possible locations must
give the same decision. The failing input in a comparison is arbitrary.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {g : Game m} {x y z : Row m} {i j : Fin m}
  {I Q U : List (Fin m)}

namespace Game

theorem some_pos (ok : g.OK x) (pos : 0 < g.R) : ∃ i, 0 < x i := by
  apply Classical.byContradiction
  intro no
  have h := Batch.total_supported (x := x) (E := []) (by simp)
    (fun i _ => Nat.eq_zero_of_not_pos fun p => no ⟨i,p⟩)
  simp only [List.map_nil,List.sum_nil] at h
  have := ok.2
  omega

theorem first_small (ok : g.OK x) (few : g.R ≤ 2) :
    AboveN x 2 (↑g.R - 1) := by
  apply (above_two_iff _ _).mpr
  have two := g.rank
  have big := g.room
  have h (i : Fin m) : ∃ j, i ≠ j := by
    obtain ⟨j,_,miss⟩ := untouched (Q := [i]) (List.nodup_finRange m)
      (by simp only [List.length_cons,List.length_nil,List.length_finRange]; omega)
    exact ⟨j,Ne.symm (by simpa using miss)⟩
  by_cases pos : 0 < g.R
  · obtain ⟨i,hi⟩ := some_pos ok pos
    by_cases enough : g.R ≤ x i
    · obtain ⟨j,ne⟩ := h i
      exact ⟨i,j,ne,by omega⟩
    obtain ⟨j,ne,unit,_⟩ := one_left (i := i) ok (by omega)
    exact ⟨i,j,ne,by omega⟩
  obtain ⟨j,ne⟩ := h ⟨0,by omega⟩
  exact ⟨_,j,ne,by omega⟩

theorem visible (high : 3 ≤ g.R) (good : g.Good y)
    (limit : ∀ j, j ∉ U → y j ≤ 1) : ∃ i ∈ U, 0 < y i := by
  apply Classical.byContradiction
  intro none
  have cap (j) : y j ≤ 1 := by
    by_cases hj : j ∈ U
    · have := Nat.eq_zero_of_not_pos (fun h => none ⟨j,hj,h⟩ : ¬0 < y j)
      omega
    exact limit j hj
  obtain ⟨i,pos⟩ := some_pos good.ok (by omega)
  obtain ⟨j,_,_,mass,_⟩ := good.support pos (by have := cap i; omega)
  have := cap i
  have := cap j
  omega

theorem relocate (h : g.Good y) (ok : g.OK z) (same : Agree U y z)
    (vis : ∃ i ∈ U, 0 < y i) (limit : ∀ j, j ∉ U → y j ≤ 1)
    (unit : ∀ i ∈ U, y i + 1 = g.R → ∀ j, j ∉ U → g.Yes (pair i (y i) j 1)) :
    g.Yes z := by
  obtain ⟨i,hi,pos⟩ := vis
  have eq := same i hi
  by_cases full : g.R ≤ y i
  · rw [← same_one (h.ok.2.trans ok.2.symm) (by rw [h.ok.2]; exact full) eq]
    exact h.yes
  obtain ⟨j,ne,p,mass,_⟩ := h.support pos (by omega)
  by_cases seen : j ∈ U
  · rw [← same_pair ne (h.ok.2.trans ok.2.symm) (by rw [h.ok.2,mass]; omega)
        eq (same j seen)]
    exact h.yes
  have := limit j seen
  obtain ⟨l,il,one,matchz⟩ := one_left (i := i) ok (by omega)
  by_cases hl : l ∈ U
  · have give := (same l hl).trans one
    rw [← same_pair il (h.ok.2.trans ok.2.symm) (by rw [h.ok.2]; omega) eq (same l hl)]
    exact h.yes
  rw [matchz,← eq]
  exact unit i hi (by omega) l hl

theorem agree_all (ay : Agree I y x) (az : Agree I z x) (same : Agree Q y z) :
    Agree (I ++ Q) y z := by
  intro i hi
  rcases List.mem_append.mp hi with u | u
  · exact (ay i u).trans (az i u).symm
  exact same i u

theorem hidden (high : 3 ≤ g.R) (fits : I.length + Q.length ≤ g.D + g.k/2)
    (limit : ∀ y, g.Good y → Agree I y x → ∀ j, j ∉ I ++ Q → y j ≤ 1)
    (unit : ∀ y, g.Good y → Agree I y x → ∀ i ∈ I ++ Q, y i + 1 = g.R →
      ∀ j, j ∉ I ++ Q → g.Yes (pair i (y i) j 1)) : g.Finish I x := by
  refine ⟨Q,fits,?_⟩
  intro y z hy hz ay az same
  exact relocate hy hz (agree_all ay az same) (visible high hy (limit _ hy ay))
    (limit _ hy ay) (unit _ hy ay)

end Game

namespace Core

variable (d : Core g)

theorem shift (sub : d.C ⊆ U) (good : g.Good y) (hi : i ∈ U)
    (sum : y i + 1 = g.R) (hj : j ∉ U) : g.Yes (pair i (y i) j 1) :=
  (d.accept (i := i) (j := j) (a := y i) (v := 1) (fun e => hj (e ▸ hi)) sum (d.bound good i) (fun h => hj (sub h)) (g.pos j)).yes

theorem read_core (fits : U.length ≤ g.D + g.k/2) (sub : d.C ⊆ U)
    (light : g.R ≤ 2 ∨ ∀ y, g.Good y → ∀ i, i ∉ U → y i ≤ 1) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  apply Game.plan U fits
  intro x _
  refine ⟨[],by simpa using fits,?_⟩
  intro y z hy hz ay az _
  have same : Agree U y z := fun i hi => (ay i hi).trans (az i hi).symm
  by_cases few : g.R ≤ 2
  · by_cases vis : ∃ i ∈ U, 0 < y i
    · have limit (j) (hj : j ∉ U) : y j ≤ 1 := by
        obtain ⟨i,hi,pos⟩ := vis
        have := pair_le y (i := i) (j := j) (fun e => hj (e ▸ hi))
        have := hy.ok.2
        omega
      exact Game.relocate hy hz same vis limit (fun _ hi h _ hj => d.shift sub hy hi h hj)
    apply voteN_true.mpr
    refine ⟨Game.first_small hz few,d.alone hz ?_⟩
    intro i hi
    rw [← same i (sub hi)]
    exact Nat.eq_zero_of_not_pos fun h => vis ⟨i,sub hi,h⟩
  have limit := light.resolve_left few y hy
  exact Game.relocate hy hz same (Game.visible (by omega) hy limit) limit
    (fun _ hi h _ hj => d.shift sub hy hi h hj)

/-- Finish a first list contained in a sufficient larger list. Only
the extra positions count towards the second list. -/
theorem extend (ni : I.Nodup) (nu : U.Nodup) (sub : I ⊆ U)
    (fits : U.length ≤ g.D + g.k/2) (contains : d.C ⊆ U) (high : 3 ≤ g.R)
    (light : ∀ y, g.Good y → Agree I y x → ∀ i, i ∉ U → y i ≤ 1) :
    g.Finish I x := by
  obtain ⟨Q,_,mem,len,_⟩ := OrderedGap.complement nu ni sub
  refine ⟨Q,by omega,?_⟩
  intro y z hy hz ay az same
  have all : Agree U y z := by
    intro i hi
    by_cases seen : i ∈ I
    · exact (ay i seen).trans (az i seen).symm
    exact same i ((mem i).mpr ⟨hi,seen⟩)
  have cap := light y hy ay
  exact Game.relocate hy hz all (Game.visible high hy cap) cap
    (fun _ hi h _ hj => d.shift contains hy hi h hj)

theorem free_unit (hi : i ∉ d.C) (le : y i ≤ g.c i) (sum : y i + 1 = g.R)
    (slack : 1 ≤ d.s) (ne : i ≠ j) : g.Yes (pair i (y i) j 1) := by
  have h : 1 ≤ d.u j := by unfold u; have := g.pos j; split <;> omega
  rw [pair_swap ne]
  exact (d.accept ne.symm (by omega) h hi le).yes

#print axioms read_core
#print axioms extend
#print axioms free_unit

end Core
end Transfers.ExactTotal
