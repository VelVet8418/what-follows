import GatesMass

/-!
# Which answers are possible if the first row stays inside the core?
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}

theorem total_sum (s : Board m) (x : Row m) :
    total x = (s.core.map x).sum + (s.tail.map x).sum := by
  rw [total,← (s.perm.map x).sum_nat,List.map_append,List.sum_append]

theorem core_sum (s : Board m) (x : Row m) :
    (s.core.map x).sum = (s.A.map x).sum + (s.side.map x).sum := by
  simp only [core,side,List.map_append,List.sum_append]
  omega

theorem side_sum (s : Board m) (x : Row m) :
    (s.side.map x).sum = (s.B.map x).sum + (s.G.map x).sum := by
  rw [side,List.map_append,List.sum_append]

theorem Witness.off (w : s.Witness x X) (h : i ∉ X) : x i = 0 :=
  Nat.eq_zero_of_not_pos (fun pos => h ((w.mem i).mpr pos))

theorem Witness.near (w : s.Witness x X) (hx : s.OK x) (hi : i ∈ X) :
    s.c i ≤ x i + 1 := by
  have cap := w.cap
  have mass := w.mass
  rw [Batch.list_mass _ hi] at cap
  rw [Batch.list_mass _ hi,R] at mass
  have := mass_sum_le (U := X.erase i) (fun k _ => hx.1 k)
  omega

/-- Missing even one gate leaves at least n large columns and
one more column of capacity at least three. -/
theorem Witness.gates (w : s.Witness x X) (core : X ⊆ s.core) : s.G ⊆ X := by
  intro g hg
  apply Decidable.byContradiction
  intro miss
  have pick : ∃ j ∈ X, ∀ i ∈ X.erase j, i ∉ s.G := by
    by_cases present : ∃ h ∈ X, h ∈ s.G
    · obtain ⟨h,hh,gate⟩ := present
      refine ⟨h,hh,?_⟩
      intro k hk gk
      have ⟨ne,mem⟩ := w.nd.mem_erase_iff.mp hk
      have gh : g ≠ h := fun e => miss (e.symm ▸ hh)
      have gk' : g ≠ k := fun e => miss (e.symm ▸ mem)
      have nd : [g,k,h].Nodup := by simp [gh,gk',ne]
      have sub : [g,k,h] ⊆ s.G := by simp [List.cons_subset,hg,gate,gk]
      have := nd.length_le_of_subset sub
      simp [s.lenG] at this
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil X (List.ne_nil_of_length_pos (by rw [w.len]; omega))
    exact ⟨j,hj,fun i hi gi => present ⟨i,List.mem_of_mem_erase hi,gi⟩⟩
  obtain ⟨j,hj,other⟩ := pick
  have high (i) (hi : i ∈ X.erase j) : s.n + 3 ≤ s.c i := by
    rcases s.in_core.mp (core (List.mem_of_mem_erase hi)) with b | a | gate
    · rw [s.cb _ b]; omega
    · rw [s.ca _ a]; omega
    exact False.elim (other i hi gate)
  have bound := mass_floor high
  rw [List.length_erase_of_mem hj,w.len,Nat.add_sub_cancel] at bound
  change s.S ≤ _ at bound
  have cap := w.cap
  rw [Batch.list_mass _ hj] at cap
  have := s.capC (core hj)
  omega

def Inner (s : Board m) (x : Row m) :=
  (s.core.map x).sum = s.R ∧ 4 ≤ (s.G.map x).sum ∧
  (s.A.map x).sum + 1 ≠ s.S ∧ (s.side.map x).sum + 2 ≠ s.R

theorem Witness.inner (w : s.Witness x X) (hx : s.OK x) (core : X ⊆ s.core) :
    s.Inner x := by
  have mass : (s.core.map x).sum = s.R := Nat.le_antisymm
    (Nat.le_trans (Batch.subtotal_le s.ndC x) (Nat.le_of_eq hx.2))
    (Nat.le_trans (Nat.le_of_eq w.mass.symm) (mass_sub w.nd core x))
  have gates : 4 ≤ (s.G.map x).sum := by
    have lo (i) (hi : i ∈ s.G) : 2 ≤ x i := by
      have := w.near hx (w.gates core hi)
      have := s.cg _ hi
      omega
    have := mass_floor lo
    rw [s.lenG] at this
    exact this
  have eq := s.core_sum x
  have e := s.side_sum x
  refine ⟨mass,gates,?_,?_⟩
  · unfold R at mass
    omega
  · intro h
    have two : (s.A.map x).sum = 2 := by omega
    have flat (i) (hi : i ∈ s.A) : x i = 0 := by
      by_cases mem : i ∈ X
      · have := w.near hx mem
        have := s.ca _ hi
        have := Batch.cell_le_mass x hi
        have := s.large
        omega
      exact w.off mem
    rw [mass_const flat,Nat.mul_zero] at two
    omega

#print axioms Witness.gates
#print axioms Witness.inner

end Transfers.Gates.Board
