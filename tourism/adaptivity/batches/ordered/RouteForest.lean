import RoutePlan

/-!
# Compiling an ordered tree

Use the first-child / next-sibling representation below the unqueried
root. A trace lists both the selected path and every position tested.
The trace relation is purely combinatorial and independent of input rows.
-/
namespace Transfers.OrderedGap
variable {m : Nat}

/-- A forest of children. A leaf ends a selected path, whereas
an empty forest means that no child was selected. -/
inductive Forest (m : Nat) where
  | leaf
  | empty
  | node (i : Fin m) (down next : Forest m)

namespace Forest
variable {f : Forest m} {A q : List (Fin m)}

/-- The chosen positions A are exactly the downward steps. The
trace q counts both downward and sideways steps, one per query. -/
inductive Trace : Forest m → List (Fin m) → List (Fin m) → Prop where
  | done : Trace .leaf [] []
  | take {i down next A q} : Trace down A q → Trace (.node i down next) (i :: A) (i :: q)
  | skip {i down next A q} : Trace next A q → Trace (.node i down next) A (i :: q)

def scan : Forest m → Tree m
  | .leaf => .leaf true
  | .empty => .leaf false
  | .node i down next => .ask i (fun n => if n = 0 then next.scan else down.scan)

theorem Trace.visits (t : Trace f A q) : A ⊆ q := by
  induction t with
  | done => exact fun _ h => h
  | take _ ih =>
    intro i hi
    exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (fun h => ih h))
  | skip _ ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)

theorem Trace.run (t : Trace f A q) (nd : q.Nodup) (x : Row m)
    (matchRow : ∀ i ∈ q, i ∈ A ↔ 0 < x i) : f.scan.path x = q := by
  induction t with
  | done => rfl
  | @take i down next A q _ ih =>
    have pos := (matchRow i List.mem_cons_self).mp List.mem_cons_self
    have ⟨miss,nq⟩ := List.nodup_cons.mp nd
    have step (j) (hj : j ∈ q) : j ∈ A ↔ 0 < x j := by
      have ne : j ≠ i := fun e => miss (e ▸ hj)
      simpa only [List.mem_cons,ne,false_or] using matchRow j (List.mem_cons_of_mem i hj)
    rw [scan,Tree.path,ite_eq_right (Nat.ne_of_gt pos),ih nq step]
  | @skip i down next A q t ih =>
    have ⟨miss,nq⟩ := List.nodup_cons.mp nd
    have zero := Nat.eq_zero_of_not_pos fun h =>
      miss (t.visits ((matchRow i List.mem_cons_self).mpr h))
    rw [scan,Tree.path,ite_eq_left zero,ih nq (fun _ h => matchRow _ (List.mem_cons_of_mem i h))]

end Forest

namespace Board
variable {d : Board m} {f : Forest m}

/-- Every capacity-selected set is realized by some path, in either
list order. A trace need only be simple along the particular path. -/
def Encodes (d : Board m) (f : Forest m) :=
  ∀ P, d.Route P → ∃ A q, A.Perm P ∧ Forest.Trace f A q ∧ q.Nodup ∧ q ⊆ d.H ∧
    q.length ≤ d.s + d.Z.length ∧ (d.Primary P → q.length ≤ d.s)

theorem Encodes.scans (code : d.Encodes f) : d.Scans f.scan := by
  intro P r x high
  obtain ⟨A,q,perm,t,nd,sub,bound,fast⟩ := code P r
  have eq := t.run nd x (fun i hi => perm.mem_iff.trans (high _ (sub hi)))
  rw [eq]
  exact ⟨fun _ h => t.visits (perm.mem_iff.mpr h),nd,sub,bound,fast⟩

end Board

#print axioms Forest.Trace.visits
#print axioms Forest.Trace.run
#print axioms Board.Encodes.scans

end Transfers.OrderedGap
