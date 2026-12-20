import BatchFamily
import BatchFacts

/-!
# A family attaining the full saving from a+p+1 columns onward

The first row has the smaller rank a. The a-1 largest columns form A,
the p intermediate columns form W, B has capacity two and L consists
of unit columns. H bounds all intermediate capacities.
-/

namespace Transfers.Compact

variable {m : Nat}

def N (H : Nat) := 2 * H - 1
def totalX (a H : Nat) := (a - 1) * N H + 1
def capX (a H : Nat) : Int := ↑(totalX a H) - 1
def capY (c : Row m) (W : List (Fin m)) : Int := ↑(W.map c).sum - 2

noncomputable def decision (c : Row m) (a p H : Nat) (W : List (Fin m)) :
    Row m → Bool := voteN c a p (capX a H) (capY c W)

structure Family (c : Row m) (a p H : Nat) (A W : List (Fin m))
    (B : Fin m) (L : List (Fin m)) : Prop where
  two : 2 ≤ a
  ap : a ≤ p
  la : A.length + 1 = a
  lw : W.length = p
  nl : L ≠ []
  order : (A ++ W ++ B :: L).Perm (List.finRange m)
  ca : ∀ i ∈ A, c i = N H
  cw : ∀ i ∈ W, 4 ≤ c i ∧ c i ≤ H
  inj : ∀ i ∈ W, ∀ j ∈ W, c i = c j → i = j
  cb : c B = 2
  cl : ∀ i ∈ L, c i = 1

/-- The remaining first-row mass after all entries in A are known. -/
def residual (c x : Row m) (A : List (Fin m)) : Nat :=
  (A.map (other c x)).sum + 1

def Test (c x : Row m) (A W : List (Fin m)) (B : Fin m) : Prop :=
  residual c x A = 1 ∨
  (residual c x A = 2 ∧ x B = 2) ∨
  (∃ w ∈ W, c w = residual c x A ∧ x w = residual c x A ∧
    ∃ i ∈ A, other c x i + 1 = residual c x A)

/-- A single formula can be used both in lower bounds and in the
two-batch strategy. -/
def Classified (c : Row m) (a p H : Nat) (A W : List (Fin m)) (B : Fin m) : Prop :=
  ∀ x, Feasible c (totalX a H) x → (decision c a p H W x = true ↔ Test c x A W B)

end Transfers.Compact
