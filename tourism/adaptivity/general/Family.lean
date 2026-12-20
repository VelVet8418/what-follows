import Top

/-!
# Parameters of the matching examples

For 2 ≤ a ≤ p ≤ q, use one distinguished column, p high columns,
q candidate columns and p unit columns. Full columns in the first
row play the two roles described by High and Chosen.
-/

namespace Transfers.Match

variable {m : Nat}

def totalX (a : Nat) := a * (a + 1)
def capX (a : Nat) : Int := ↑(totalX a) - 1
def capY (a p : Nat) : Int := ↑(p * (a + 1)) - 1

noncomputable def decision (c : Row m) (a p : Nat) : Row m → Bool :=
  voteN c a p (capX a) (capY a p)

structure Family (c : Row m) (a p q : Nat) (o : Fin m)
    (H B U : List (Fin m)) : Prop where
  two : 2 ≤ a
  ap : a ≤ p
  pq : p ≤ q
  order : (o :: (H ++ B ++ U)).Perm (List.finRange m)
  lh : H.length = p
  lb : B.length = q
  lu : U.length = p
  co : c o = 2 * a
  ch : ∀ t ∈ H, c t = a + 1
  cb : ∀ t ∈ B, c t = a
  cu : ∀ t ∈ U, c t = 1

def High (x : Row m) (a : Nat) (H : List (Fin m)) : Prop :=
  ∃ S : List (Fin m), S.Nodup ∧ S.length = a ∧ S ⊆ H ∧ ∀ t ∈ S, x t = a + 1

def Chosen (x : Row m) (a : Nat) (B : List (Fin m)) : Prop :=
  ∃ S : List (Fin m), S.Nodup ∧ S.length + 1 = a ∧ S ⊆ B ∧ ∀ t ∈ S, x t = a

variable {c : Row m} {a p q : Nat} {o : Fin m} {H B U : List (Fin m)}

theorem Family.nd (fam : Family c a p q o H B U) : (o :: (H ++ B ++ U)).Nodup :=
  fam.order.nodup_iff.mpr (List.nodup_finRange m)

theorem Family.member (fam : Family c a p q o H B U) (t : Fin m) :
    t = o ∨ t ∈ H ∨ t ∈ B ∨ t ∈ U := by
  have := fam.order.mem_iff.mpr (List.mem_finRange t)
  simpa only [List.mem_cons, List.mem_append, or_assoc] using this

theorem Family.pos (fam : Family c a p q o H B U) (t : Fin m) : 0 < c t := by
  have := fam.two
  rcases fam.member t with rfl | h | h | h
  · rw [fam.co]
    omega
  · rw [fam.ch _ h]
    omega
  · rw [fam.cb _ h]
    omega
  · rw [fam.cu _ h]
    omega

theorem Family.count (fam : Family c a p q o H B U) : m = 1 + p + q + p := by
  have h := fam.order.length_eq
  simp only [List.length_cons, List.length_append, List.length_finRange,
    fam.lh, fam.lb, fam.lu] at h
  omega

end Transfers.Match
