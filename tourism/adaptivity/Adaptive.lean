import Transfers

/-!
# Deterministic column queries

The tree can branch on every natural answer. Its correctness and depth
are tested on feasible inputs. Repeated questions count separately.
-/

namespace Transfers

variable {m : Nat}

inductive Tree (m : Nat) where
  | leaf (b : Bool)
  | ask (i : Fin m) (next : Nat → Tree m)

def Tree.eval : Tree m → Row m → Bool
  | .leaf b, _ => b
  | .ask i next, x => (next (x i)).eval x

def Tree.path : Tree m → Row m → List (Fin m)
  | .leaf _, _ => []
  | .ask i next, x => i :: (next (x i)).path x

def Tree.Solves (t : Tree m) (c : Row m) (R : Nat) (f : Row m → Bool) : Prop :=
  ∀ x, Feasible c R x → t.eval x = f x

def Tree.Within (t : Tree m) (c : Row m) (R d : Nat) : Prop :=
  ∀ x, Feasible c R x → (t.path x).length ≤ d

def AdaptiveAtMost (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat) : Prop :=
  ∃ t : Tree m, t.Solves c R f ∧ t.Within c R d

def AdaptiveMinimum (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat) : Prop :=
  AdaptiveAtMost c R f d ∧ ∀ n, AdaptiveAtMost c R f n → d ≤ n

end Transfers
