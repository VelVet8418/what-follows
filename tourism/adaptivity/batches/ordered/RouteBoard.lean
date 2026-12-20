import GapBoard

/-!
# A conditional construction for two unequal peak lengths

The first rank is s+1, the second k. A high block H is followed by
Z, O and L of capacities three, two and one. All hypotheses about
the code carried by H are explicit. No particular encoding is assumed.
-/
namespace Transfers.OrderedGap

open Gap

variable {m : Nat} {x : Row m} {A C : List (Fin m)}

/-- Complete a sublist of positions to a partition of C. -/
theorem complement (nc : C.Nodup) (na : A.Nodup) (sub : A ⊆ C) :
    ∃ W : List (Fin m), W.Nodup ∧ (∀ i, i ∈ W ↔ i ∈ C ∧ i ∉ A) ∧
      W.length + A.length = C.length ∧
      ∀ x : Row m, (W.map x).sum + (A.map x).sum = (C.map x).sum := by
  let p := fun i => decide (i ∈ A)
  let W := C.filter (fun i => !p i)
  let U := C.filter p
  have nu : U.Nodup := List.filter_sublist.nodup nc
  have perms : (U ++ W).Perm C := List.filter_append_perm p C
  have left : U ⊆ A := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have right : A ⊆ U := fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩
  have len := perms.length_eq
  rw [List.length_append] at len
  have := nu.length_le_of_subset left
  have := na.length_le_of_subset right
  refine ⟨W,List.filter_sublist.nodup nc,fun i => by simp [W,p],by omega,?_⟩
  intro x
  have eq := (perms.map x).sum_nat
  rw [List.map_append,List.sum_append] at eq
  have := mass_sub nu left x
  have := mass_sub na right x
  omega

/-- A list of at most as many columns as a largest block has no more mass. -/
theorem top_bound {A : List (Fin m)} {v : Nat} (nc : C.Nodup) (low : ∀ i ∈ C, v ≤ x i)
    (high : ∀ i, i ∉ C → x i ≤ v) (na : A.Nodup) (len : A.length ≤ C.length) :
    (A.map x).sum ≤ (C.map x).sum := by
  by_cases eq : A.length = C.length
  · exact top_sum_le nc low high na eq
  obtain ⟨i,_,miss⟩ := untouched (Q := A) nc (by omega)
  have larger := top_bound (A := i :: A) nc low high (List.nodup_cons.mpr ⟨miss,na⟩)
    (by rw [List.length_cons]; omega)
  rw [List.map_cons,List.sum_cons] at larger
  omega
termination_by C.length - A.length
decreasing_by rw [List.length_cons]; omega

structure Board (m : Nat) where
  s : Nat
  k : Nat
  S : Nat
  V : Nat
  c : Row m
  H : List (Fin m)
  Z : List (Fin m)
  O : List (Fin m)
  L : List (Fin m)
  first : 1 ≤ s
  second : s + 1 ≤ k
  positive : 1 ≤ V
  budget : 1 ≤ Z.length ∧ Z.length < k
  lenH : H.length + Z.length = s + k
  lenO : k ≤ O.length + Z.length
  lenL : k ≤ L.length
  perm : (H ++ Z ++ O ++ L).Perm (List.finRange m)
  sorted : H.Pairwise (fun a b => c b ≤ c a)
  high : ∀ i ∈ H, 4 ≤ c i
  cz : ∀ i ∈ Z, c i = 3
  co : ∀ i ∈ O, c i = 2
  cl : ∀ i ∈ L, c i = 1
  balance : ((H ++ Z).map c).sum = S + V
  few : ∀ W : List (Fin m), W.Nodup → W.length = s - 1 → (W.map c).sum + 6 ≤ S
  many : ∀ W : List (Fin m), W.Nodup → W.length = s + 1 → W ⊆ H →
    S + 2 < (W.map c).sum
  isolated : ∀ W : List (Fin m), W.Nodup → W.length = s → W ⊆ H →
    (W.map c).sum + 2 ≠ S

namespace Board

variable (d : Board m) {i : Fin m}

def core := d.H ++ d.Z
def outside := d.O ++ d.L
def middle := d.Z ++ d.O
def active := d.core ++ d.O
def R := d.S + 1
def depth := d.O.length + d.s + d.Z.length
def cost := d.O.length + d.s + d.k

noncomputable def vote := voteN d.c (d.s + 1) d.k (↑d.S) ((↑d.V : Int) - 1)
abbrev OK (x : Row m) := Feasible d.c d.R x
abbrev Yes (x : Row m) := d.vote x = true

theorem yes_iff : d.Yes x ↔ AboveN x (d.s + 1) (↑d.S) ∧
    AboveN (other d.c x) d.k ((↑d.V : Int) - 1) := voteN_true

theorem whole : (d.core ++ d.outside).Perm (List.finRange m) := by
  simpa only [core,outside,List.append_assoc] using d.perm

theorem nd : (d.core ++ d.outside).Nodup := d.whole.symm.nodup (List.nodup_finRange m)
theorem ndC : d.core.Nodup := (List.nodup_append.mp d.nd).1
theorem ndT : d.outside.Nodup := (List.nodup_append.mp d.nd).2.1
theorem ndH : d.H.Nodup := (List.nodup_append.mp d.ndC).1
theorem ndZ : d.Z.Nodup := (List.nodup_append.mp d.ndC).2.1
theorem ndO : d.O.Nodup := (List.nodup_append.mp d.ndT).1
theorem ndActive : d.active.Nodup :=
  (List.nodup_append.mp (d.perm.symm.nodup (List.nodup_finRange m))).1

theorem ndM : d.middle.Nodup := by
  refine List.nodup_append.mpr ⟨d.ndZ,d.ndO,?_⟩
  rintro i hi j hj rfl
  have := d.cz i hi
  have := d.co i hj
  omega

theorem lenC : d.core.length = d.s + d.k := by rw [core,List.length_append,d.lenH]
theorem lenActive : d.active.length = d.cost := by rw [active,List.length_append,d.lenC,cost]; omega
theorem room : d.cost + (d.s + 1) ≤ m := by
  have h : (d.active ++ d.L).length = (List.finRange m).length := d.perm.length_eq
  rw [List.length_append,List.length_finRange,d.lenActive] at h
  have := d.lenL
  have := d.second
  omega

theorem cover (i) : i ∈ d.core ∨ i ∈ d.outside :=
  List.mem_append.mp (d.whole.mem_iff.mpr (List.mem_finRange i))

theorem cent (h : i ∈ d.core) : 3 ≤ d.c i := by
  rcases List.mem_append.mp h with h | h
  · have := d.high i h; omega
  · rw [d.cz i h]; omega

theorem small (h : i ∈ d.outside) : 1 ≤ d.c i ∧ d.c i ≤ 2 := by
  rcases List.mem_append.mp h with h | h
  · rw [d.co i h]; omega
  · rw [d.cl i h]; omega

theorem offH (h : i ∉ d.H) : d.c i ≤ 3 := by
  rcases d.cover i with hc | ht
  · rw [d.cz i ((List.mem_append.mp hc).resolve_left h)]; omega
  have := d.small ht
  omega

theorem pos (i) : 0 < d.c i := by
  rcases d.cover i with hc | ht
  · have := d.cent hc; omega
  have := d.small ht
  omega

theorem tc (ht : i ∈ d.outside) : i ∉ d.core := by
  intro hc
  have := d.cent hc
  have := d.small ht
  omega

theorem notH (ht : i ∈ d.outside) : i ∉ d.H :=
  fun h => d.tc ht (List.mem_append.mpr (.inl h))

theorem mid (h : i ∈ d.middle) : 2 ≤ d.c i ∧ d.c i ≤ 3 := by
  rcases List.mem_append.mp h with h | h
  · rw [d.cz i h]; omega
  · rw [d.co i h]; omega

theorem midH (h : i ∈ d.middle) : i ∉ d.H := by
  intro h'
  have := d.high i h'
  have := d.mid h
  omega

theorem someO : ∃ j, j ∈ d.O := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by have := d.lenO; have := d.budget; omega))

/-- A path is represented by its positions, in any order. -/
structure Route (d : Board m) (P : List (Fin m)) : Prop where
  nd : P.Nodup
  len : P.length = d.s
  sub : P ⊆ d.H
  level : (P.map d.c).sum + 1 = d.S ∨ (P.map d.c).sum = d.S

def Primary (P : List (Fin m)) := (P.map d.c).sum + 1 = d.S
def Regular (P : List (Fin m)) := (P.map d.c).sum = d.S

/-- One primary route plus regular routes cover the high block. -/
def Coverage := ∃ P, d.Route P ∧ d.Primary P ∧
  ∀ i ∈ d.H, i ∉ P → ∃ A, d.Route A ∧ d.Regular A ∧ i ∈ A

end Board

#print axioms complement
#print axioms top_bound
#print axioms Board.room

end Transfers.OrderedGap
