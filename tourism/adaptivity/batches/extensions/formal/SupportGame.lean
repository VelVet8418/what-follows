import SupportReplies
import SupportLeaves

/-!
# The finite support tests

Both predicates use only membership of triples in a family and a
predicate on single columns. Lists in these tests name positions.
-/
namespace Transfers.DisjointSupport

variable {m : Nat}

abbrev Family (m : Nat) := List (Fin m) → Prop

def Matches (I J E : List (Fin m)) : Prop :=
  ∀ i ∈ I, i ∈ E ↔ i ∈ J

def UniformOn (Q E : List (Fin m)) : Prop :=
  (∀ i, i ∉ Q → i ∈ E) ∨ (∀ i, i ∉ Q → i ∉ E)

/-- The two follow-ups are for at least two units and exactly one unit.
The budget b excludes previous questions in I. -/
structure PairPlan (f : Family m) (big : Fin m → Prop) (I : List (Fin m))
    (i j : Fin m) (b : Nat) : Prop where
  heavy : ∃ Q : List (Fin m), Q.length ≤ b ∧
    ∀ l, l ∉ I ++ Q → f [i,j,l] → ¬ big l
  light : ∃ Q : List (Fin m), Q.length ≤ b ∧
    ∀ l a, l ∉ I ++ Q → a ∉ I ++ Q → f [i,j,l] → f [i,j,a]

def Terminal (f : Family m) (I J : List (Fin m)) : Prop :=
  ∀ E, f E → Matches I J E → ∀ i, i ∉ I → i ∈ E

/-- Before the second positive consider the zero and positive branches.
The test at the second positive has no further adaptive choices. -/
inductive Screen (f : Family m) (big : Fin m → Prop) :
    List (Fin m) → List (Fin m) → Nat → Prop
  | stop {I J b} : Terminal f I J → Screen f big I J b
  | first {I i b} : i ∉ I → Screen f big (i :: I) [] b →
      Screen f big (i :: I) [i] b → Screen f big I [] (b+1)
  | second {I i j b} : j ∉ I → Screen f big (j :: I) [i] b →
      PairPlan f big (j :: I) i j b → Screen f big I [i] (b+1)

/-- A common first list and sufficient continuation tests. -/
def Plan (f : Family m) (big : Fin m → Prop) (d : Nat) : Prop :=
  ∃ I : List (Fin m), I.length ≤ d ∧
    (∀ J : List (Fin m), J ⊆ I → J.length ≤ 1 →
      ∃ Q : List (Fin m), Q.length ≤ d-I.length ∧
        ∀ E, f E → Matches I J E → UniformOn (I ++ Q) E) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PairPlan f big I i j (d-I.length)

structure Problem (m : Nat) where
  c : Row m
  R : Nat
  k : Nat
  v : Int
  pos : ∀ i, 0 < c i
  sep : Separated c R 3 k v

namespace Problem

variable (s : Problem m)

abbrev family : Family m := Admissible s.c s.R 3 s.k s.v
abbrev big (i : Fin m) := 2 ≤ s.c i
noncomputable def vote := voteN s.c 3 s.k (↑s.R - 1) s.v
abbrev OK (x : Row m) := Feasible s.c s.R x
abbrev Yes (x : Row m) := s.vote x = true
abbrev Cert (x : Row m) (I : List (Fin m)) := Forces s.c s.R 3 s.k s.v x I

variable {s} {x : Row m} {E I J : List (Fin m)} {i j l : Fin m}

theorem passing (hx : s.OK x) (yes : s.Yes x) :
    ∃ E, s.family E ∧ ∀ i, i ∈ E ↔ 0 < x i :=
  (support_iff s.sep hx).mp yes

theorem reorder (ok : s.family E) (nd : I.Nodup) (len : I.length = 3) (sub : I ⊆ E) :
    s.family I := by
  have rev := Gap.reverse_sub nd sub (by simp [len,ok.len])
  obtain ⟨W,nw,lw,aw,cap⟩ := ok.other_peak
  exact ⟨nd,len,Nat.le_trans ok.room (Gap.mass_sub ok.nd rev s.c),W,nw,lw,
    fun a h => aw a (sub h),cap⟩

theorem third (ok : s.family E) (hi : i ∈ E) (hj : j ∈ E) (ne : i ≠ j) :
    ∃ l, s.family [i,j,l] ∧ ∀ a, a ∈ E ↔ a ∈ [i,j,l] := by
  obtain ⟨l,hl,hole⟩ := untouched (Q := [i,j]) ok.nd (by simp [ok.len])
  have nd : [i,j,l].Nodup := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hole
    simp [ne,Ne.symm hole.1,Ne.symm hole.2]
  have sub : [i,j,l] ⊆ E := by simp [hi,hj,hl]
  have rev := Gap.reverse_sub nd sub (by simp [ok.len])
  exact ⟨l,reorder ok nd rfl sub,fun _ => ⟨fun h => rev h,fun h => sub h⟩⟩

/-- Reserve both candidates still to come by filling just the first
observed positive to capacity. -/
theorem first_full (ok : s.family E) (hi : i ∈ E) :
    ∃ x, s.OK x ∧ s.Yes x ∧ x i = s.c i ∧ ∀ a, a ∈ E ↔ 0 < x a := by
  obtain ⟨j,hj,ji⟩ := Gates.remaining hi ok.nd (by rw [ok.len]; decide)
  obtain ⟨l,cand,mem⟩ := third ok hi hj ji.symm
  obtain ⟨x,hx,yes,xi,_,_,off⟩ := (full_reply s.sep cand).2
  refine ⟨x,hx,yes,xi,fun a => (mem a).trans ⟨fun h => cand.positive s.sep hx off h,?_⟩⟩
  exact fun pos => Decidable.byContradiction fun miss => (Nat.ne_of_gt pos) (off a miss)

end Problem
end Transfers.DisjointSupport
