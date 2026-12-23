import BatchOrigin
import GapBoard

/-!
Relabel columns and delete any number of public zero columns.
The retained dimension must be at least each rank used by voteN.
-/
namespace Transfers

structure ColumnIndex (m n : Nat) where
  col : Fin n → Fin m
  back : Fin m → Fin n
  left : ∀ i, back (col i) = i

namespace ColumnIndex
variable {m n R h k D : Nat} {U V : Int} {c x : Row m} {y : Row n}
variable (s : ColumnIndex m n)

def pull (x : Row m) : Row n := fun i => x (s.col i)

def push (y : Row n) : Row m := fun i => if s.col (s.back i) = i then y (s.back i) else 0

def Keeps (x : Row m) := ∀ i, s.col (s.back i) ≠ i → x i = 0

theorem pull_push (y : Row n) : s.pull (s.push y) = y := by
  funext i
  simp [pull,push,s.left]

theorem push_pull (keep : s.Keeps x) : s.push (s.pull x) = x := by
  funext i
  unfold push pull
  split
  next h => rw [h]
  next h => exact (keep i h).symm

theorem keeps_push (y : Row n) : s.Keeps (s.push y) := by
  intro i hi
  simp [push,hi]

theorem keeps_row (keep : s.Keeps c) (hx : Feasible c R x) : s.Keeps x := by
  intro i hi
  have := hx.1 i
  have := keep i hi
  omega

theorem nodup_map {r t : Nat} {f : Fin r → Fin t} {L : List (Fin r)}
    (nd : L.Nodup) (inj : ∀ i ∈ L, ∀ j ∈ L, f i = f j → i=j) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons i L ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      have eq := inj j (List.mem_cons.mpr (.inr hj)) i (by simp) e
      exact miss (eq ▸ hj)
    exact ih rest fun a ha b hb => inj a (List.mem_cons.mpr (.inr ha)) b
      (List.mem_cons.mpr (.inr hb))

theorem clean {L : List (Fin n)} (nd : L.Nodup) : (L.map s.col).Nodup := by
  apply nodup_map nd
  intro i _ j _ eq
  rw [← s.left i,eq,s.left]

theorem total_pull (keep : s.Keeps x) : total (s.pull x) = total x := by
  have off (i) (hi : i ∉ (List.finRange n).map s.col) : x i = 0 :=
    keep i (fun eq => hi (List.mem_map.mpr ⟨s.back i,List.mem_finRange _,eq⟩))
  rw [Batch.total_supported (s.clean (List.nodup_finRange n)) off,List.map_map]
  rfl

theorem feasible_pull (keep : s.Keeps c) (hx : Feasible c R x) :
    Feasible (s.pull c) R (s.pull x) :=
  ⟨fun i => hx.1 (s.col i),(s.total_pull (s.keeps_row keep hx)).trans hx.2⟩

theorem feasible_push (hy : Feasible (s.pull c) R y) : Feasible c R (s.push y) := by
  constructor
  · intro i
    unfold push
    split
    next eq =>
      have h : y (s.back i) ≤ c (s.col (s.back i)) := hy.1 _
      rwa [eq] at h
    exact Nat.zero_le _
  rw [← s.total_pull (s.keeps_push y),s.pull_push,hy.2]

private theorem fill {L : List (Fin n)} (nd : L.Nodup) (le : L.length ≤ k) (size : k ≤ n) :
    ∃ W, W.Nodup ∧ W.length = k ∧ L ⊆ W := by
  by_cases eq : L.length = k
  · exact ⟨L,nd,eq,fun _ h => h⟩
  have fresh : ∃ i, i ∉ L := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange n ⊆ L := by
      intro i _
      exact Decidable.byContradiction fun h => no ⟨i,h⟩
    have := (List.nodup_finRange n).length_le_of_subset sub
    rw [List.length_finRange] at this
    omega
  obtain ⟨i,hi⟩ := fresh
  obtain ⟨W,nw,len,sub⟩ := fill (List.nodup_cons.mpr ⟨hi,nd⟩)
    (by rw [List.length_cons]; omega : (i :: L).length ≤ k) size
  exact ⟨W,nw,len,fun _ h => sub (List.mem_cons.mpr (.inr h))⟩
termination_by k-L.length
decreasing_by rw [List.length_cons]; omega

theorem above (keep : s.Keeps x) (size : k ≤ n) :
    AboveN (s.pull x) k U ↔ AboveN x k U := by
  constructor
  · rintro ⟨W,nd,len,high⟩
    refine ⟨W.map s.col,s.clean nd,by rw [List.length_map,len],?_⟩
    rw [List.map_map]
    exact high
  rintro ⟨W,nd,len,high⟩
  let f := fun i => decide (s.col (s.back i) = i)
  let E := W.filter f
  have key (i) (hi : i ∈ E) : s.col (s.back i) = i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have mass (L : List (Fin m)) : ((L.filter f).map x).sum = (L.map x).sum := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases ok : s.col (s.back i) = i
      · have h : f i = true := decide_eq_true ok
        simp [h,ih]
      have h : f i = false := decide_eq_false ok
      simp [h,ih,keep i ok]
  have clean' : (E.map s.back).Nodup := by
    apply nodup_map (nd.filter _)
    intro i hi j hj eq
    rw [← key i hi,eq,key j hj]
  have bound : (E.map s.back).length ≤ k := by
    rw [List.length_map,← len]
    exact List.length_filter_le _ _
  obtain ⟨A,na,la,sub⟩ := fill clean' bound size
  refine ⟨A,na,la,?_⟩
  have ub := Gap.mass_sub clean' sub (s.pull x)
  have eq : (E.map s.back).map (s.pull x) = E.map x := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact congrArg x (key i hi)
  rw [eq,show (E.map x).sum = (W.map x).sum from mass W] at ub
  omega

theorem vote (keep : s.Keeps c) (hx : Feasible c R x) (H : h ≤ n) (K : k ≤ n) :
    voteN (s.pull c) h k U V (s.pull x) = voteN c h k U V x := by
  have ko : s.Keeps (other c x) := by
    intro i hi
    simp [other,keep i hi]
  rw [Bool.eq_iff_iff,voteN_true,voteN_true,PassN,PassN]
  exact and_congr (s.above (s.keeps_row keep hx) H) (s.above ko K)

#print axioms vote
end ColumnIndex
end Transfers
