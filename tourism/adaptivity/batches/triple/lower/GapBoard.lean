import BatchOrigin
import TwoBatch

/-!
# Equal ranks with a two-batch penalty of rank minus one

Use n = r - 1. Lists B, A, [g], O, L are the five capacity classes.
Only the first row is queried. Both success thresholds use inclusive
integer counts, encoded as one less in the strict voteN predicate.
-/

namespace Transfers.Gap

variable {m : Nat} {U V : List (Fin m)} {x y : Row m} {k i : Fin m}

/-- Monotonicity for sums on sets of positions. -/
theorem mass_sub (nd : U.Nodup) (sub : U ⊆ V) (x : Row m) :
    (U.map x).sum ≤ (V.map x).sum := by
  induction U generalizing V with
  | nil => simp
  | cons i U ih =>
    have hi := sub List.mem_cons_self
    obtain ⟨miss, nu⟩ := List.nodup_cons.mp nd
    have smaller : U ⊆ V.erase i := by
      intro a ha
      have ne : a ≠ i := fun eq => miss (eq ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem i ha))
    rw [Batch.list_mass x hi, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih nu smaller) _

theorem reverse_sub (nd : U.Nodup) (sub : U ⊆ V) (len : V.length ≤ U.length) :
    V ⊆ U := by
  intro i hi
  apply Decidable.byContradiction
  intro miss
  have inc : i :: U ⊆ V := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact hi
    exact sub h
  have := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset inc
  rw [List.length_cons] at this
  omega

theorem mass_const {a : Nat} (flat : ∀ i ∈ U, x i = a) :
    (U.map x).sum = U.length * a := by
  rw [List.map_congr_left (g := fun _ => a) flat]
  simp [List.map_const', List.sum_replicate_nat]

theorem mass_floor {a : Nat} (lo : ∀ i ∈ U, a ≤ x i) :
    U.length * a ≤ (U.map x).sum := by
  have := mass_sum_le (x := fun _ => a) lo
  simpa [List.map_const', List.sum_replicate_nat] using this

theorem mass_tight (le : ∀ i ∈ U, x i ≤ y i)
    (eq : (U.map y).sum ≤ (U.map x).sum) (hi : i ∈ U) : x i = y i := by
  have rem := mass_sum_le (U := U.erase i) (x := x) (y := y)
    (fun k hk => le k (List.mem_of_mem_erase hk))
  rw [Batch.list_mass x hi, Batch.list_mass y hi] at eq
  have := le i hi
  omega

theorem outside_zero (nd : U.Nodup) (big : total x ≤ (U.map x).sum)
    (miss : i ∉ U) : x i = 0 := by
  have hi := Batch.subtotal_le (List.nodup_cons.mpr ⟨miss,nd⟩) x
  rw [List.map_cons, List.sum_cons] at hi
  omega

structure Board (m : Nat) where
  n : Nat
  B : List (Fin m)
  A : List (Fin m)
  g : Fin m
  O : List (Fin m)
  L : List (Fin m)
  c : Row m
  large : 2 ≤ n
  lenB : B.length = n
  lenA : A.length = n
  lenO : n ≤ O.length
  lenL : n + 1 ≤ L.length
  order : (B ++ A ++ [g] ++ O ++ L).Perm (List.finRange m)
  cb : ∀ i ∈ B, c i = n + 4
  ca : ∀ i ∈ A, c i = n + 3
  cg : c g = 3
  co : ∀ i ∈ O, c i = 2
  cl : ∀ i ∈ L, c i = 1

namespace Board

variable (s : Board m)

def core := s.B ++ s.A ++ [s.g]
def tail := s.O ++ s.L
def active := s.core ++ s.O
def S := s.n * (s.n + 3)
def H := s.n * (s.n + 4)
def R := s.S + 1
def depth := s.O.length + s.n + 1
def cost := s.O.length + 2 * s.n + 1

noncomputable def answer := voteN s.c (s.n + 1) (s.n + 1) (↑s.S) (↑(s.H + 2))

abbrev OK (x : Row m) := Feasible s.c s.R x
abbrev Yes (x : Row m) := s.answer x = true

theorem yes_iff : s.Yes x ↔ AboveN x (s.n + 1) (↑s.S) ∧
    AboveN (other s.c x) (s.n + 1) (↑(s.H + 2)) := voteN_true

theorem sizes : s.H = s.S + s.n ∧ (s.n - 1) * (s.n + 4) + 4 = s.S := by
  have e : s.H = s.S + s.n := Nat.mul_succ _ _
  have t : (s.n - 1 + 1) * (s.n + 4) = s.H := by
    rw [show s.n - 1 + 1 = s.n by have := s.large; omega]
    rfl
  rw [Nat.succ_mul] at t
  omega

theorem perm : (s.core ++ s.tail).Perm (List.finRange m) := by
  simpa only [core,tail,List.append_assoc] using s.order

theorem nd : (s.core ++ s.tail).Nodup := s.perm.symm.nodup (List.nodup_finRange m)
theorem ndC : s.core.Nodup := (List.nodup_append.mp s.nd).1
theorem ndT : s.tail.Nodup := (List.nodup_append.mp s.nd).2.1
theorem ndB : s.B.Nodup := (List.nodup_append.mp (List.nodup_append.mp s.ndC).1).1
theorem ndA : s.A.Nodup := (List.nodup_append.mp (List.nodup_append.mp s.ndC).1).2.1
theorem ndO : s.O.Nodup := (List.nodup_append.mp s.ndT).1
theorem ndL : s.L.Nodup := (List.nodup_append.mp s.ndT).2.1
theorem ndActive : s.active.Nodup :=
  (List.nodup_append.mp (s.order.symm.nodup (List.nodup_finRange m))).1

theorem lenC : s.core.length = 2 * s.n + 1 := by
  simp [core,s.lenB,s.lenA]; omega

theorem lenActive : s.active.length = s.cost := by
  rw [active,List.length_append,s.lenC,cost]
  omega

theorem room : s.cost + (s.n + 1) ≤ m := by
  have len := s.perm.length_eq
  rw [List.length_append,s.lenC,tail,List.length_append,List.length_finRange] at len
  have := s.lenL
  unfold cost
  omega

theorem cover (i : Fin m) : i ∈ s.core ∨ i ∈ s.tail :=
  List.mem_append.mp (s.perm.mem_iff.mpr (List.mem_finRange i))

theorem in_core : i ∈ s.core ↔ i ∈ s.B ∨ i ∈ s.A ∨ i = s.g := by
  simp [core]

theorem in_tail : i ∈ s.tail ↔ i ∈ s.O ∨ i ∈ s.L := List.mem_append

theorem ab (ha : i ∈ s.A) (hb : i ∈ s.B) : False := by
  have := s.ca i ha
  have := s.cb i hb
  omega

theorem ag (ha : i ∈ s.A) : i ≠ s.g := by
  rintro rfl
  have := s.ca _ ha
  have := s.cg
  have := s.large
  omega

theorem bg (hb : i ∈ s.B) : i ≠ s.g := by
  rintro rfl
  have := s.cb _ hb
  have := s.cg
  omega

theorem capC (h : i ∈ s.core) : 3 ≤ s.c i ∧ s.c i ≤ s.n + 4 := by
  rcases s.in_core.mp h with h | h | h
  · rw [s.cb _ h]; omega
  · rw [s.ca _ h]; omega
  · rw [h, s.cg]; omega

theorem capT (h : i ∈ s.tail) : 1 ≤ s.c i ∧ s.c i ≤ 2 := by
  rcases s.in_tail.mp h with h | h
  · rw [s.co _ h]; omega
  · rw [s.cl _ h]; omega

theorem cap (i : Fin m) : 0 < s.c i ∧ s.c i ≤ s.n + 4 := by
  rcases s.cover i with h | h
  · have := s.capC h; omega
  · have := s.capT h; omega

theorem tc (ht : i ∈ s.tail) (hc : i ∈ s.core) : False := by
  have := s.capT ht
  have := s.capC hc
  omega

theorem ta (ht : i ∈ s.tail) : i ∉ s.A := fun ha => s.tc ht (s.in_core.mpr (.inr (.inl ha)))
theorem tb (ht : i ∈ s.tail) : i ∉ s.B := fun hb => s.tc ht (s.in_core.mpr (.inl hb))
theorem tg (ht : i ∈ s.tail) : i ≠ s.g := fun hg => s.tc ht (s.in_core.mpr (.inr (.inr hg)))

theorem massA : (s.A.map s.c).sum = s.S := (mass_const s.ca).trans (by rw [s.lenA]; rfl)
theorem massB : (s.B.map s.c).sum = s.H := (mass_const s.cb).trans (by rw [s.lenB]; rfl)

theorem massC : (s.core.map s.c).sum = s.S + (s.H + 3) := by
  simp [core, s.massA, s.massB, s.cg]
  omega

theorem someB : ∃ b, b ∈ s.B := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by rw [s.lenB]; have := s.large; omega))
theorem someA : ∃ a, a ∈ s.A := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by rw [s.lenA]; have := s.large; omega))
theorem someO : ∃ j, j ∈ s.O := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by have := s.lenO; have := s.large; omega))
theorem someL : ∃ j, j ∈ s.L := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by have := s.lenL; omega))

end Board

#print axioms mass_sub
#print axioms mass_tight
#print axioms Board.sizes
#print axioms Board.massC

end Transfers.Gap
