import BalancePeaks

/-!
# The one-input gap on an explicit family of rank (2,p) problems

The theorem applies to all positive budgets through p. For each budget
one fixed list attains the best concentration among all correct trees.
-/
namespace Transfers.Balance
variable {m R p u : Nat} {H : List (Fin m)} {c : Row m} {b : Fin m}

/-- The first p columns have capacity 2R−1, the next has capacity R−1,
and u trailing columns have capacity one. -/
def layout (p u R : Nat) : Row (p+u+1) :=
  fun t => if t.val < p then 2*R-1 else if t.val = p then R-1 else 1

theorem exists_example (hp : 2 ≤ p) (hu : 2 ≤ u) (hr : 3 ≤ R) :
    ∃ (H : List (Fin (p+u+1))) (b : Fin (p+u+1)),
      H.length = p ∧ Example (layout p u R) R H b := by
  let send : Fin p → Fin (p+u+1) := fun i => ⟨i.val,by omega⟩
  let L := (List.finRange p).map send
  let b : Fin (p+u+1) := ⟨p,by omega⟩
  have len : L.length = p := by simp [L]
  have mem (t : Fin (p+u+1)) : t ∈ L ↔ t.val < p := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact i.isLt
    intro h
    exact List.mem_map.mpr ⟨⟨t.val,h⟩,List.mem_finRange _,rfl⟩
  refine ⟨L,b,len,hr,by omega,?_,?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_finRange p)
    intro x y _ _ ne eq
    have he : (send x).val = (send y).val := congrArg Fin.val eq
    exact ne (Fin.ext he)
  · intro j hj
    simp only [layout,(mem _).mp hj,↓reduceIte]
    omega
  · simp [layout,b]
    omega
  · intro j hj jb
    have ne : j.val ≠ p := fun eq => jb (Fin.ext eq)
    simp [layout,ne,show ¬ j.val < p from fun h => hj ((mem _).mpr h)]
  refine ⟨⟨p+1,by omega⟩,⟨p+2,by omega⟩,?_⟩
  simp only [mem,b,ne_eq,Fin.mk.injEq]
  omega

theorem Example.front (ex : Example c R H b)
    (order : List (Fin m)) (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i))
    (a : Nat) (budget : a < H.length) :
    ∃ i, Top c [] (i::order.take a) ∧ c b < c i ∧
      (∀ j ∈ order.take a, c b < c j) ∧ (order.take a).length = a ∧
      ∀ j, j ∈ i::order.take a ↔ j ∈ order.take (a+1) := by
  have size : H.length ≤ order.length := ex.nd.length_le_of_subset
    (fun {i} _ => perm.mem_iff.mpr (List.mem_finRange i))
  have pos : a < order.length := by omega
  let i := order[a]
  let W := order.take a
  have plus : order.take (a+1) = W ++ [i] := List.take_succ_eq_append_getElem pos
  have large (j) (hj : j ∈ order.take (a+1)) : c b < c j := by
    by_cases h : j ∈ H
    · exact (ex.split_capacity j).mp h
    have miss : ∃ t ∈ H, t ∉ order.take (a+1) := by
      apply Classical.byContradiction
      intro none
      have sub : H ⊆ order.take (a+1) :=
        fun {_} hx => Classical.byContradiction fun e => none ⟨_,hx,e⟩
      have := (List.nodup_cons.mpr ⟨h,ex.nd⟩).length_le_of_subset
        (List.cons_subset.mpr ⟨hj,sub⟩)
      rw [List.length_cons,List.length_take] at this
      omega
    obtain ⟨t,ht,off⟩ := miss
    have inside := perm.mem_iff.mpr (List.mem_finRange t)
    rw [← List.take_append_drop (a+1) order] at inside
    exact Nat.lt_of_lt_of_le ((ex.split_capacity t).mp ht)
      (sorted.rel_of_mem_take_of_mem_drop hj ((List.mem_append.mp inside).resolve_left off))
  have lt : c b < c i := large i (by simp [plus])
  have high (j) (hj : j ∈ W) := large j (by simp [plus,hj])
  have top := prefix_top c order (a+1) perm sorted
  have mem (j) : j ∈ i::W ↔ j ∈ order.take (a+1) := by simp [plus,or_comm]
  have front : Top c [] (i::W) := by
    refine ⟨?_,by simp,?_⟩
    · rw [plus] at top
      have split := List.nodup_append.mp top.nd
      exact List.nodup_cons.mpr
        ⟨fun h => split.2.2 _ h _ List.mem_cons_self rfl,split.1⟩
    intro j hj t free absent
    exact top.larger j ((mem _).mp hj) t free (fun h => absent ((mem _).mpr h))
  exact ⟨i,front,lt,high,List.length_take_of_le (Nat.le_of_lt pos),mem⟩

theorem Example.every_budget (ex : Example c R H b)
    (order : List (Fin m)) (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i))
    (a : Nat) (budget : a < H.length) :
    let f := decidePeak c R H
    ∃ A : Tree m, A.Solves c R f ∧ (∀ x, A.path x = b::order.take a) ∧ A.Within c R (a+1) ∧
      (∀ T : Tree m, T.Solves c R f → T.Within c R (a+1) →
        ∀ k n, Fits (Feasible c R) A.path k n → Fits (Feasible c R) T.path k n) ∧
      ∀ k n, (Fits (Feasible c R) (fun _ => order.take (a+1)) k n →
              Fits (Feasible c R) A.path k n) ∧
        (Fits (Feasible c R) A.path k n →
          Fits (Feasible c R) (fun _ => order.take (a+1)) k (n-1)) := by
  dsimp only
  let W := order.take a
  obtain ⟨i,front,lt,high,length,mem⟩ := ex.front order perm sorted a budget
  have ne : b ≠ i := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
  obtain ⟨A,ok,paths,opt,limits⟩ := sandwich ne (Nat.le_of_eq ex.middle.symm)
    (prefix_top c order a perm sorted) high front (Nat.le_of_lt lt) ex.mixed
    (ex.enough List.mem_cons_self)
  have len : (b::W).length = a+1 := by
    simp only [W,List.length_cons,length]
  rw [len] at opt
  refine ⟨A,ok,paths,fun x _ => Nat.le_of_eq ((congrArg List.length (paths x)).trans len),opt,?_⟩
  intro k n
  have reorder (r : Nat) : Fits (Feasible c R) (fun _ => i::W) k r ↔
      Fits (Feasible c R) (fun _ => order.take (a+1)) k r := by
    have same (x y : Row m) : Agree (i::W) x y ↔ Agree (order.take (a+1)) x y :=
      ⟨fun h j hj => h j ((mem _).mpr hj),fun h j hj => h j ((mem _).mp hj)⟩
    simp only [Fits,same]
  rw [← reorder n,← reorder (n-1)]
  exact limits k n

#print axioms exists_example
#print axioms Example.every_budget

end Transfers.Balance
