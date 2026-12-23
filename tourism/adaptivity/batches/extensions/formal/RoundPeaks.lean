import Top
import RoundDelay

/-!
# A compact evaluator for top-three decisions

Process one column at a time. Retain just the largest sums obtainable
by using zero, one, two, and three different columns. A full score at
rank three is equivalent to the original existential triple definition.
-/
namespace Transfers.Rounds
variable {m : Nat} {i : Fin m} {L W : List (Fin m)} {x c : Row m} {s t k : Nat}

structure Scores where
  one : Nat
  two : Nat
  three : Nat
  deriving DecidableEq

def blank : Scores := ⟨0,0,0⟩

def push (a : Nat) (p : Scores) : Scores :=
  ⟨max p.one a, max p.two (a+p.one), max p.three (a+p.two)⟩

def scores (x : Row m) (L : List (Fin m)) : Scores :=
  L.foldr (fun i p => push (x i) p) blank

structure Best (L : List (Fin m)) (x : Row m) (k s : Nat) : Prop where
  upper : ∀ W : List (Fin m), W ⊆ L → W.Nodup → W.length ≤ k → (W.map x).sum ≤ s
  attain : ∃ W : List (Fin m), W ⊆ L ∧ W.Nodup ∧ W.length ≤ k ∧ (W.map x).sum = s

theorem best_zero : Best L x 0 0 := by
  refine ⟨?_,[],by simp⟩
  intro W _ _ len
  rw [List.length_eq_zero_iff.mp (by omega : W.length = 0)]
  simp

theorem best_empty : Best [] x k 0 := by
  refine ⟨?_,[],by simp⟩
  intro W sub _ _
  cases W with
  | nil => simp
  | cons i tail => exact False.elim (List.not_mem_nil (sub List.mem_cons_self))

theorem Best.step (out : i ∉ L) (left : Best L x (k+1) s) (right : Best L x k t) :
    Best (i::L) x (k+1) (max s (x i+t)) := by
  constructor
  · intro W sub nd len
    by_cases mem : i ∈ W
    · have inside : W.erase i ⊆ L := by
        intro j hj
        exact (List.mem_cons.mp (sub (List.erase_subset hj))).resolve_left
          (nd.mem_erase_iff.mp hj).1
      have small := right.upper _ inside (nd.erase i)
        (by rw [List.length_erase_of_mem mem]; omega)
      have mass := ((List.perm_cons_erase mem).map x).sum_nat
      rw [mass,List.map_cons,List.sum_cons]
      omega
    have inside : W ⊆ L := fun {_} hj =>
      (List.mem_cons.mp (sub hj)).resolve_left (fun e => mem (e ▸ hj))
    have := left.upper _ inside nd len
    omega
  by_cases ge : x i+t ≤ s
  · obtain ⟨A,sub,nd,len,sum⟩ := left.attain
    exact ⟨A,fun _ h => List.mem_cons_of_mem _ (sub h),nd,len,by omega⟩
  obtain ⟨A,sub,nd,len,sum⟩ := right.attain
  exact ⟨i::A,List.cons_subset_cons _ sub,List.nodup_cons.mpr
    ⟨fun h => out (sub h),nd⟩,by simpa using len,by rw [List.map_cons,List.sum_cons]; omega⟩

theorem best_scores (nd : L.Nodup) :
    Best L x 1 (scores x L).one ∧ Best L x 2 (scores x L).two ∧
      Best L x 3 (scores x L).three := by
  induction L with
  | nil => exact ⟨best_empty,best_empty,best_empty⟩
  | cons i L ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b,c⟩ := ih rest
    exact ⟨a.step out best_zero,b.step out a,c.step out b⟩

theorem grow {W : List (Fin m)} (sub : W ⊆ L) (nd : W.Nodup) (nl : L.Nodup) (len : W.length ≤ k)
    (enough : k ≤ L.length) (x : Row m) :
    ∃ A : List (Fin m), A.Nodup ∧ A.length = k ∧ (W.map x).sum ≤ (A.map x).sum := by
  by_cases done : W.length = k
  · exact ⟨W,nd,done,Nat.le_refl _⟩
  have miss : ∃ j ∈ L, j ∉ W := by
    apply Classical.byContradiction
    intro none
    have rev : L ⊆ W := fun {_} h => Classical.byContradiction fun e => none ⟨_,h,e⟩
    have := nl.length_le_of_subset rev
    omega
  obtain ⟨j,hj,away⟩ := miss
  obtain ⟨A,unique,size,le⟩ := grow (List.cons_subset.mpr ⟨hj,sub⟩)
    (List.nodup_cons.mpr ⟨away,nd⟩) nl (by rw [List.length_cons]; omega) enough x
  rw [List.map_cons,List.sum_cons] at le
  exact ⟨A,unique,size,by omega⟩
termination_by k-W.length
decreasing_by rw [List.length_cons]; omega

theorem third_iff (enough : 3 ≤ m) (x : Row m) (u : Nat) :
    AboveN x 3 ((u : Int)-1) ↔ u ≤ (scores x (List.finRange m)).three := by
  have top := (best_scores (x := x) (List.nodup_finRange m)).2.2
  constructor
  · rintro ⟨A,nd,len,peak⟩
    have := top.upper A (fun {i} _ => List.mem_finRange i) nd (Nat.le_of_eq len)
    omega
  intro high
  obtain ⟨W,sub,nd,len,sum⟩ := top.attain
  obtain ⟨A,unique,size,le⟩ := grow sub nd (List.nodup_finRange m) len (by simpa using enough) x
  exact ⟨A,unique,size,by omega⟩

structure Game (m : Nat) where
  c : Row m
  R : Nat
  u : Nat
  v : Nat

namespace Game
variable (g : Game m)

noncomputable def f := voteN g.c 3 3 ((g.u : Int)-1) ((g.v : Int)-1)

def label (x : Row m) : Bool :=
  decide (g.u ≤ (scores x (List.finRange m)).three ∧
    g.v ≤ (scores (other g.c x) (List.finRange m)).three)

theorem label_eq (enough : 3 ≤ m) (x : Row m) : g.label x = g.f x := by
  rw [Bool.eq_iff_iff,f,voteN_true,PassN,third_iff enough,third_iff enough]
  simp [label]

#print axioms label_eq
end Game
end Transfers.Rounds
