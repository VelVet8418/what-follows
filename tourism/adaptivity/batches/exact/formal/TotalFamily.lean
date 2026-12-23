import TotalBudget
import RouteFinish

/-!
# A shorter family at the rank-two total

A contains a sevens, b is a six, Z contains e threes, O contains
q twos, and L contains t units. Put k = a + e. The first threshold
and total are eight. The second threshold is seven below the capacity
of A, b and Z taken together.
-/
namespace Transfers.ExactTotal

variable {m : Nat}

structure Family (m : Nat) where
  c : Row m
  A : List (Fin m)
  b : Fin m
  Z : List (Fin m)
  O : List (Fin m)
  L : List (Fin m)
  someA : 1 ≤ A.length
  lengthZ : A.length ≤ Z.length
  lengthO : A.length ≤ O.length
  lengthL : 1 ≤ L.length
  perm : (A ++ [b] ++ Z ++ O ++ L).Perm (List.finRange m)
  ca : ∀ i ∈ A, c i = 7
  cb : c b = 6
  cz : ∀ i ∈ Z, c i = 3
  co : ∀ i ∈ O, c i = 2
  cl : ∀ i ∈ L, c i = 1

namespace Family
variable (f : Family m) {i : Fin m}

def k := f.A.length + f.Z.length
def V := 7 * f.A.length + 3 * f.Z.length - 1
def H := f.A ++ [f.b]
def C := f.H ++ f.Z
def M := f.Z ++ f.O
def T := f.O ++ f.L
def active := f.C ++ f.O
def depth := f.O.length + 1 + f.Z.length
def cost := f.depth + f.A.length
def shortCost := f.O.length + 1 + f.A.length + f.L.length
def price := if f.Z.length = 1 ∧ f.L.length = 1 then f.depth
  else min f.cost (max f.depth f.shortCost)
noncomputable def vote := voteN f.c 2 f.k 7 (↑f.V - 1)
abbrev OK (x : Row m) := Feasible f.c 8 x
abbrev Yes (x : Row m) := f.vote x = true

theorem whole : (f.C ++ f.T).Perm (List.finRange m) := by
  simpa only [C,H,T,List.append_assoc] using f.perm

theorem nd : (f.C ++ f.T).Nodup := f.whole.symm.nodup (List.nodup_finRange _)
theorem nc : f.C.Nodup := (List.nodup_append.mp f.nd).1
theorem nt : f.T.Nodup := (List.nodup_append.mp f.nd).2.1
theorem nh : f.H.Nodup := (List.nodup_append.mp f.nc).1
theorem nz : f.Z.Nodup := (List.nodup_append.mp f.nc).2.1
theorem na : f.A.Nodup := (List.nodup_append.mp f.nh).1
theorem no : f.O.Nodup := (List.nodup_append.mp f.nt).1
theorem nl : f.L.Nodup := (List.nodup_append.mp f.nt).2.1
theorem nactive : f.active.Nodup :=
  (List.nodup_append.mp (f.perm.symm.nodup (List.nodup_finRange _))).1

theorem inH : i ∈ f.H ↔ i ∈ f.A ∨ i = f.b := by simp [H]
theorem inC : i ∈ f.C ↔ i ∈ f.H ∨ i ∈ f.Z := List.mem_append
theorem inT : i ∈ f.T ↔ i ∈ f.O ∨ i ∈ f.L := List.mem_append
theorem inM : i ∈ f.M ↔ i ∈ f.Z ∨ i ∈ f.O := List.mem_append
theorem hb : f.b ∈ f.H := f.inH.mpr (.inr rfl)
theorem hc (h : i ∈ f.H) : i ∈ f.C := f.inC.mpr (.inl h)
theorem zc (h : i ∈ f.Z) : i ∈ f.C := f.inC.mpr (.inr h)
theorem ot (h : i ∈ f.O) : i ∈ f.T := f.inT.mpr (.inl h)
theorem lt (h : i ∈ f.L) : i ∈ f.T := f.inT.mpr (.inr h)
theorem ha (h : i ∈ f.A) : i ∈ f.H := f.inH.mpr (.inl h)
theorem ab (h : i ∈ f.A) : i ≠ f.b := by
  intro eq
  have := f.ca i h
  rw [eq,f.cb] at this
  contradiction

theorem cover (i) : i ∈ f.C ∨ i ∈ f.T :=
  List.mem_append.mp (f.whole.mem_iff.mpr (List.mem_finRange i))

theorem high (h : i ∈ f.H) : 6 ≤ f.c i ∧ f.c i ≤ 7 := by
  rcases f.inH.mp h with a | e
  · rw [f.ca i a]; decide
  rw [e,f.cb]; decide

theorem center (h : i ∈ f.C) : 3 ≤ f.c i ∧ f.c i ≤ 7 := by
  rcases f.inC.mp h with a | z
  · have := f.high a; omega
  rw [f.cz i z]; decide

theorem small (h : i ∈ f.T) : 1 ≤ f.c i ∧ f.c i ≤ 2 := by
  rcases f.inT.mp h with o | l
  · rw [f.co i o]; decide
  rw [f.cl i l]; decide

theorem middle (h : i ∈ f.M) : 2 ≤ f.c i ∧ f.c i ≤ 3 := by
  rcases f.inM.mp h with z | o
  · rw [f.cz i z]; decide
  rw [f.co i o]; decide

theorem caps (i) : 1 ≤ f.c i ∧ f.c i ≤ 7 := by
  rcases f.cover i with c | t
  · have := f.center c; omega
  have := f.small t; omega

theorem ct (hc : i ∈ f.C) (ht : i ∈ f.T) : False := by
  have := f.center hc
  have := f.small ht
  omega

theorem hm (hh : i ∈ f.H) (hm : i ∈ f.M) : False := by
  have := f.high hh
  have := f.middle hm
  omega

theorem nm : f.M.Nodup := append_nd f.nz f.no
  (fun _ ho hz => f.ct (f.zc hz) (f.ot ho))

theorem extra : f.b ∉ f.A := fun h => f.ab h rfl

theorem high_middle (hi : i ∈ f.H) : i ∉ f.M := fun h => f.hm hi h
theorem high_tail (hi : i ∈ f.H) : i ∉ f.T := fun h => f.ct (f.hc hi) h

theorem z_pos : ∃ i, i ∈ f.Z := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (Nat.le_trans f.someA f.lengthZ))
theorem o_pos : ∃ i, i ∈ f.O := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (Nat.le_trans f.someA f.lengthO))

theorem lenC : f.C.length = f.k + 1 := by simp [C,H,k]; omega
theorem lenA : f.active.length = f.cost := by
  rw [active,List.length_append,f.lenC]
  unfold k cost depth
  omega
theorem total_columns : m = f.cost + f.L.length := by
  have h : (f.active ++ f.L).length = (List.finRange m).length := f.perm.length_eq
  rw [List.length_append,List.length_finRange,f.lenA] at h
  exact h.symm

theorem balance : (f.C.map f.c).sum = 7 + f.V := by
  rw [C,H,List.map_append,List.sum_append,List.map_append,List.sum_append,
    Gap.mass_const f.ca,Gap.mass_const f.cz]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f.cb,V]
  have := f.someA
  omega

theorem enough : f.depth + 2 ≤ m ∧ f.price + 2 ≤ m := by
  have size := f.total_columns
  have := f.someA
  have := f.lengthL
  have := f.lengthZ
  unfold price cost shortCost depth at *
  split <;> omega

#print axioms balance
#print axioms enough

end Family
end Transfers.ExactTotal
