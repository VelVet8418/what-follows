import ColumnTransport
namespace Transfers.ColumnIndex
variable {m n R h k D : Nat} {U V : Int} {c : Row m}

theorem sorted (c : Row m) :
    ∃ s : ColumnIndex m m, (∀ j, s.col (s.back j)=j) ∧
      ∀ i j, i ≤ j → s.pull c j ≤ s.pull c i := by
  let le := fun i j => decide (c j ≤ c i)
  let L := (List.finRange m).mergeSort le
  have perm : L.Perm (List.finRange m) := List.mergeSort_perm _ _
  have len : L.length = m := perm.length_eq.trans List.length_finRange
  have nd := perm.nodup_iff.mpr (List.nodup_finRange m)
  have order : List.Pairwise (fun i j => le i j = true) L := by
    apply List.pairwise_mergeSort
    · intro i j k a b
      simp [le] at *
      omega
    intro i j
    simp [le]
    omega
  let f := fun i : Fin m => L[i.val]'(by omega)
  have surj (j : Fin m) : ∃ i, f i = j := by
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_finRange j))
    exact ⟨⟨i.val,by omega⟩,eq⟩
  have inj {i j} (eq : f i=f j) : i=j := by
    have diff (i j : Fin m) (lt : i.val < j.val) : f i ≠ f j :=
      List.pairwise_iff_getElem.mp nd i.val j.val (by omega) (by omega) lt
    by_cases a : i.val < j.val
    · exact False.elim (diff i j a eq)
    by_cases b : j.val < i.val
    · exact False.elim (diff j i b eq.symm)
    omega
  let g := fun j => Classical.choose (surj j)
  have right (j) : f (g j)=j := Classical.choose_spec (surj j)
  refine ⟨⟨f,g,fun i => inj (right (f i))⟩,right,?_⟩
  intro i j ij
  change c (f j) ≤ c (f i)
  by_cases eq : i=j
  · rw [eq]; exact Nat.le_refl _
  exact of_decide_eq_true
    (List.pairwise_iff_getElem.mp order i.val j.val (by omega) (by omega) (by omega))

theorem reorder (tree : AdaptiveAtMost c R (voteN c h k U V) D)
    (H : h ≤ m) (K : k ≤ m)
    (bound : ∀ d : Row m, total d=total c → (∀ i j, i ≤ j → d j ≤ d i) →
      AdaptiveAtMost d R (voteN d h k U V) D → TwoBatchAtMost d R (voteN d h k U V) (D+1)) :
    TwoBatchAtMost c R (voteN c h k U V) (D+1) := by
  obtain ⟨s,right,order⟩ := sorted c
  have keep : s.Keeps c := fun i miss => False.elim (miss (right i))
  exact s.reduce keep H K tree (bound _ (s.total_pull keep) order)

def shorten (n : Nat) : ColumnIndex (n+2) (n+1) where
  col i := ⟨i.val,by omega⟩
  back j := if h : j.val < n+1 then ⟨j.val,h⟩ else 0
  left i := by simp [i.isLt]

theorem shorten_keeps {c : Row (n+2)} (zero : c (Fin.last (n+1))=0) :
    (shorten n).Keeps c := by
  intro i miss
  by_cases h : i.val < n+1
  · exact False.elim (miss (by simp [shorten,h]))
  have eq : i = Fin.last (n+1) := by
    apply Fin.ext
    simp
    omega
  rwa [eq]

#print axioms reorder
#print axioms shorten_keeps
end Transfers.ColumnIndex
