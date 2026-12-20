import CompactBase

/-!
# Separating the four blocks and accounting for the residual mass
-/

namespace Transfers.Compact

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

theorem list_le_total (nd : Q.Nodup) (x : Row m) : (Q.map x).sum ≤ total x := by
  rw [total_eq_partial_add nd x]
  omega

theorem sum_zero (empty : ∀ i ∈ Q, x i = 0) : (Q.map x).sum = 0 := by
  rw [List.map_congr_left (g := fun _ => 0) empty]
  simp [List.map_const', List.sum_replicate_nat]

theorem sum_const {n : Nat} (fixed : ∀ i ∈ Q, x i = n) :
    (Q.map x).sum = Q.length * n := by
  rw [List.map_congr_left (g := fun _ => n) fixed]
  simp [List.map_const', List.sum_replicate_nat]

namespace Family

variable (f : Family c a p H A W B L)
include f

theorem nd : (A ++ W ++ B :: L).Nodup := f.order.symm.nodup (List.nodup_finRange _)
theorem nd_aw : (A ++ W).Nodup := (List.nodup_append.mp f.nd).1
theorem ad : A.Nodup := (List.nodup_append.mp f.nd_aw).1
theorem wd : W.Nodup := (List.nodup_append.mp f.nd_aw).2.1
theorem ld : L.Nodup := (List.nodup_cons.mp (List.nodup_append.mp f.nd).2.1).2
theorem bl : B ∉ L := (List.nodup_cons.mp (List.nodup_append.mp f.nd).2.1).1

theorem aw (hi : i ∈ A) : i ∉ W :=
  fun h => (List.nodup_append.mp f.nd_aw).2.2 i hi i h rfl

theorem al (hi : i ∈ A) : i ∉ L :=
  fun h => (List.nodup_append.mp f.nd).2.2 i (List.mem_append_left _ hi) i
    (List.mem_cons_of_mem _ h) rfl

theorem ab (hi : i ∈ A) : i ≠ B :=
  (List.nodup_append.mp f.nd).2.2 i (List.mem_append_left _ hi) B List.mem_cons_self

theorem wl (hi : i ∈ W) : i ∉ L :=
  fun h => (List.nodup_append.mp f.nd).2.2 i (List.mem_append_right _ hi) i
    (List.mem_cons_of_mem _ h) rfl

theorem wb (hi : i ∈ W) : i ≠ B :=
  (List.nodup_append.mp f.nd).2.2 i (List.mem_append_right _ hi) B List.mem_cons_self

theorem member (i : Fin m) : i ∈ A ∨ i ∈ W ∨ i = B ∨ i ∈ L := by
  simpa only [List.mem_append, List.mem_cons, or_assoc] using
    f.order.mem_iff.mpr (List.mem_finRange i)

theorem dim : m = a + p + L.length := by
  have count := f.order.length_eq
  simp only [List.length_append, List.length_cons, List.length_finRange, f.lw] at count
  have := f.la
  omega

theorem na : A ≠ [] := by
  intro nil
  have := f.la
  have := f.two
  rw [nil, List.length_nil] at *
  omega

theorem nw : W ≠ [] := by
  intro nil
  have := f.lw
  have := f.two
  have := f.ap
  rw [nil, List.length_nil] at *
  omega

theorem high : 4 ≤ H := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ f.nw
  have := f.cw i hi
  omega

theorem wide : H < N H := by
  have := f.high
  unfold N
  omega

theorem pos (i : Fin m) : 0 < c i := by
  rcases f.member i with ha | hw | rfl | hl
  · rw [f.ca i ha]
    have := f.wide
    omega
  · have := f.cw i hw
    omega
  · rw [f.cb]
    decide
  · rw [f.cl i hl]
    decide

theorem outside (hi : i ∉ A) : c i ≤ H := by
  rcases (f.member i).resolve_left hi with hw | rfl | hl
  · exact (f.cw i hw).2
  · have := f.high
    rw [f.cb]
    omega
  · have := f.high
    rw [f.cl i hl]
    omega

theorem max_cap (i : Fin m) : c i ≤ N H := by
  by_cases hi : i ∈ A
  · exact Nat.le_of_eq (f.ca _ hi)
  · exact Nat.le_trans (f.outside hi) (Nat.le_of_lt f.wide)

theorem mass (x : Row m) :
    total x = (A.map x).sum + (W.map x).sum + x B + (L.map x).sum := by
  rw [total, ← (f.order.map x).sum_nat]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem mass_A : (A.map c).sum + 1 = totalX a H := by
  have len : A.length = a - 1 := by have := f.la; omega
  rw [sum_const f.ca, len, totalX]

theorem nontrivial : 0 < totalX a H ∧ totalX a H < total c := by
  have := f.mass_A
  rw [f.mass, f.cb]
  omega

theorem residual_eq (hx : Feasible c (totalX a H) x) :
    (A.map x).sum + residual c x A = totalX a H := by
  have eq := mass_other_sum (U := A) (fun i _ => hx.1 i)
  unfold residual
  rw [← Nat.add_assoc, eq, f.mass_A]

theorem residual_sum (hx : Feasible c (totalX a H) x) :
    residual c x A = (W.map x).sum + x B + (L.map x).sum := by
  have := f.residual_eq hx
  have := f.mass x
  have := hx.2
  omega

theorem residual_bound (hx : Feasible c (totalX a H) x) (hi : i ∉ A) :
    x i ≤ residual c x A := by
  have le := list_le_total (List.nodup_cons.mpr ⟨hi,f.ad⟩) x
  rw [List.map_cons, List.sum_cons, hx.2] at le
  have := f.residual_eq hx
  omega

end Family

#print axioms Family.mass_A
#print axioms Family.residual_sum
#print axioms Family.nontrivial

end Transfers.Compact
