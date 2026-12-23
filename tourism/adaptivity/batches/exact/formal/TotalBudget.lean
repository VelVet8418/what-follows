import TotalHidden

/-!
# Budget estimates for ordinary positions

The set tail n contains the positions outside C with capacity at
least n. A single ordinary position can be paired with every other
member of a list when their individual allowances are large enough.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {g : Game m} {i j z : Fin m}
  {U W : List (Fin m)} {a e n : Nat} {x : Row m}

theorem append_nd (nu : U.Nodup) (nw : W.Nodup) (dis : ∀ i ∈ W, i ∉ U) :
    (U ++ W).Nodup := by
  refine List.nodup_append.mpr ⟨nu,nw,?_⟩
  rintro i hi j hj rfl
  exact dis i hj hi

theorem ask_all_but_one {c : Row m} {R budget : Nat} {f : Row m → Bool}
    (existsPos : 1 ≤ m) (fits : m ≤ budget+1) : TwoBatchAtMost c R f budget := by
  let i : Fin m := ⟨0,existsPos⟩
  have works : Sufficient c R f ((List.finRange m).erase i) := by
    apply sufficient_iff_covers.mpr
    rintro j l ⟨_,_,_,_,tr,_⟩
    by_cases eq : j = i
    · have ne : l ≠ i := eq ▸ tr.distinct.symm
      exact .inr ((List.mem_erase_of_ne ne).mpr (List.mem_finRange l))
    exact .inl ((List.mem_erase_of_ne eq).mpr (List.mem_finRange j))
  exact (two_batch_of_sufficient works).mono
    (by rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]; omega)

namespace Core

variable (d : Core g)

def tail (n : Nat) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (i ∉ d.C ∧ n ≤ g.c i)

theorem tail_mem : i ∈ d.tail n ↔ i ∉ d.C ∧ n ≤ g.c i := by simp [tail]

theorem nt (n) : (d.tail n).Nodup := List.filter_sublist.nodup (List.nodup_finRange m)

theorem nd_add (nu : U.Nodup) (sub : U ⊆ d.C) (n) : (U ++ d.tail n).Nodup :=
  append_nd nu (d.nt n) (fun _ h e => (d.tail_mem.mp h).1 (sub e))

theorem nct (n) : (d.C ++ d.tail n).Nodup := d.nd_add d.nd (fun _ h => h) n

theorem nyt (n) : (d.Y ++ d.tail n).Nodup := d.nd_add d.ny (fun _ h => (d.ymem.mp h).1) n

theorem low_y (hi : i ∈ d.Y) : d.b ≤ d.u i := by
  rw [d.uy hi]
  exact d.high i (d.ymem.mp hi).1

theorem limit (hi : i ∉ d.C ++ d.tail 2) : g.c i = 1 := by
  rw [List.mem_append,not_or,d.tail_mem] at hi
  have := g.pos i
  have no : ¬ 2 ≤ g.c i := fun h => hi.2 ⟨hi.1,h⟩
  omega

theorem ask_large (fits : g.k + 1 + (d.tail 2).length ≤ g.D + g.k/2) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  apply d.read_core (U := d.C ++ d.tail 2) (by rw [List.length_append,d.len]; exact fits)
    (fun _ h => List.mem_append.mpr (.inl h))
  exact .inr fun _ h i hi => Nat.le_trans (h.ok.1 i) (Nat.le_of_eq (d.limit hi))

theorem alone_cost (nd : U.Nodup) (hz : z ∉ d.C) (outside : z ∉ U)
    (pop : ∃ i, i ∈ U) (ha : 0 < a) (he : 2 ≤ e) (sum : a + e = g.R)
    (fit : a ≤ g.c z) (allow : ∀ i ∈ U, e ≤ d.u i) :
    U.length + (if 2 ≤ a then 1 else 0) ≤ g.D := by
  apply Game.star nd outside pop ha he
  intro i hi
  have ne : i ≠ z := fun eq => outside (eq ▸ hi)
  rw [pair_swap ne.symm]
  exact d.accept ne (by omega) (allow _ hi) hz fit

theorem inside_cost (nd : U.Nodup) (hz : z ∉ d.C) (seen : z ∈ U)
    (point : d.p ∈ U) (ha : 0 < a) (he : 2 ≤ e) (sum : a + e = g.R)
    (fit : a ≤ g.c z) (allow : ∀ i ∈ U, e ≤ d.u i) :
    U.length ≤ g.D + 1 ∧ (2 ≤ a → U.length ≤ g.D) := by
  have pz : d.p ≠ z := fun eq => hz (eq ▸ d.mem)
  have pop : ∃ i, i ∈ U.erase z := ⟨d.p,nd.mem_erase_iff.mpr ⟨pz,point⟩⟩
  have cost := d.alone_cost (nd.erase z) hz nd.not_mem_erase pop ha he sum fit
    (fun i h => allow i (List.mem_of_mem_erase h))
  rw [List.length_erase_of_mem seen] at cost
  split at cost <;> omega

theorem cross_cost (nu : U.Nodup) (sub : U ⊆ d.C) (hu : ∃ i, i ∈ U)
    (pop : ∃ j, j ∈ d.tail n) (ha : 2 ≤ a) (he : 2 ≤ e) (sum : a + e = g.R)
    (allow : ∀ i ∈ U, a ≤ d.u i) (small : e ≤ n) :
    U.length + (d.tail n).length ≤ g.D := by
  have dis (i) (hi : i ∈ U) (h : i ∈ d.tail n) := (d.tail_mem.mp h).1 (sub hi)
  apply Game.rectangle nu (d.nt n) dis hu pop ha he
  intro i hi j hj
  have h := d.tail_mem.mp hj
  exact d.accept (fun eq => dis i hi (eq.symm ▸ hj)) sum (allow i hi) h.1 (Nat.le_trans small h.2)

theorem ask_within (deep : g.k/2 + 2 ≤ g.D) : d.C.length ≤ g.D + g.k/2 := by
  rw [d.len]
  omega

theorem ask_none (deep : g.k/2 + 2 ≤ g.D)
    (light : g.R ≤ 2 ∨ ¬∃ i, i ∈ d.tail 2) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  apply d.read_core (d.ask_within deep) (fun _ h => h)
  refine light.imp_right ?_
  intro empty y hy i hi
  have low : ¬2 ≤ g.c i := fun h => empty ⟨i,d.tail_mem.mpr ⟨hi,h⟩⟩
  have := hy.ok.1 i
  omega

#print axioms inside_cost
#print axioms cross_cost
#print axioms ask_none

end Core
end Transfers.ExactTotal
