import SliceBound

/-!
# Relabelling individual replies

A strategy for one problem can be used on another whenever each input
of the latter maps to an input of the former, with the same label and
with each mapped answer determined by the corresponding answer alone.
-/
namespace Transfers.Leader

variable {m : Nat}

structure Replay (c : Row m) (R : Nat) (f : Row m → Bool)
    (e : Row m) (T : Nat) (g : Row m → Bool) where
  read : Fin m → Nat → Nat
  valid : ∀ x, Feasible e T x → Feasible c R (fun i => read i (x i))
  label : ∀ x, Feasible e T x → f (fun i => read i (x i)) = g x

variable {c e : Row m} {R T d : Nat} {f g : Row m → Bool}
  {I : List (Fin m)} {x y : Row m}

namespace Replay

variable (s : Replay c R f e T g)

def row (x : Row m) : Row m := fun i => s.read i (x i)

def convert : Tree m → Tree m
  | .leaf b => .leaf b
  | .ask i next => .ask i fun a => convert (next (s.read i a))

theorem run (t : Tree m) (x : Row m) :
    (s.convert t).eval x = t.eval (s.row x) ∧ (s.convert t).path x = t.path (s.row x) := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i next ih =>
    simp only [convert,Tree.eval,Tree.path,List.cons.injEq,true_and]
    exact ih (s.read i (x i))

include s

theorem tree (ok : AdaptiveAtMost c R f d) : AdaptiveAtMost e T g d := by
  obtain ⟨t,solve,len⟩ := ok
  refine ⟨s.convert t,?_,?_⟩
  · intro x hx
    exact (s.run t x).1.trans ((solve _ (s.valid x hx)).trans (s.label x hx))
  intro x hx
  rw [(s.run t x).2]
  exact len _ (s.valid x hx)

theorem agree (same : Agree I x y) : Agree I (s.row x) (s.row y) :=
  fun i hi => congrArg (s.read i) (same i hi)

theorem batch (ok : TwoBatchAtMost c R f d) : TwoBatchAtMost e T g d := by
  obtain ⟨I,plan⟩ := two_batch_iff.mp ok
  apply two_batch_iff.mpr
  refine ⟨I,?_⟩
  intro x hx
  obtain ⟨Q,len,suff⟩ := plan _ (s.valid x hx)
  refine ⟨Q,len,?_⟩
  intro y z hy hz ay az same
  rw [← s.label y hy,← s.label z hz]
  exact suff _ _ (s.valid y hy) (s.valid z hz) (s.agree ay) (s.agree az) (s.agree same)

theorem fixed (ok : Sufficient c R f I) : Sufficient e T g I := by
  intro x y hx hy same
  rw [← s.label x hx,← s.label y hy]
  exact ok _ _ (s.valid x hx) (s.valid y hy) (s.agree same)

theorem optima (back : Replay e T g c R f) (D B F P : Nat) (order : List (Fin m)) :
    (AdaptiveMinimum c R f D ↔ AdaptiveMinimum e T g D) ∧
    (TwoBatchMinimum c R f B ↔ TwoBatchMinimum e T g B) ∧
    (Minimum c R f F ↔ Minimum e T g F) ∧
    (PrefixMinimum c R f order P ↔ PrefixMinimum e T g order P) := by
  have ta (d) : AdaptiveAtMost c R f d ↔ AdaptiveAtMost e T g d := ⟨s.tree,back.tree⟩
  have tb (d) : TwoBatchAtMost c R f d ↔ TwoBatchAtMost e T g d := ⟨s.batch,back.batch⟩
  have tf (Q) : Sufficient c R f Q ↔ Sufficient e T g Q := ⟨s.fixed,back.fixed⟩
  simp only [AdaptiveMinimum,TwoBatchMinimum,Minimum,PrefixMinimum,ta,tb,tf,and_self,iff_self]

#print axioms tree
#print axioms batch
#print axioms optima

end Replay
end Transfers.Leader
