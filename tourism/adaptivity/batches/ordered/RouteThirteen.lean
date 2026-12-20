import RouteExact

/-!
# A concrete board with ranks three and four

Positions are numbered from zero. The only eligible pairs are
(3,2), (3,1), and (0,4), with sums 22, 23, and 23.
-/
namespace Transfers.OrderedGap

def thirteen : Row 13 := fun i =>
  [17,14,13,9,6,3,2,2,2,1,1,1,1][i.val]'i.isLt

namespace Example

def high : List (Fin 13) := [0,1,2,3,4]

private theorem pair {W : List (Fin 13)} (len : W.length = 2) :
    ∃ i j, W = [i,j] := by
  cases W with
  | nil => contradiction
  | cons i W =>
    cases W with
    | nil => simp at len
    | cons j W =>
      have e : W = [] := List.eq_nil_of_length_eq_zero (by
        rw [List.length_cons,List.length_cons] at len
        omega)
      exact ⟨i,j,by rw [e]⟩

private theorem few (W : List (Fin 13)) (_ : W.Nodup) (len : W.length = 1) :
    (W.map thirteen).sum + 6 ≤ 23 := by
  have small : ∀ i, thirteen i + 6 ≤ 23 := by decide
  cases W with
  | nil => contradiction
  | cons i W =>
    have e : W = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
    simpa [e] using small i

private theorem many (W : List (Fin 13)) (nd : W.Nodup) (len : W.length = 3)
    (sub : W ⊆ high) : 25 < (W.map thirteen).sum := by
  have test : ∀ i ∈ high, ∀ j ∈ high, ∀ k ∈ high,
      [i,j,k].Nodup → 25 < ([i,j,k].map thirteen).sum := by decide
  cases W with
  | nil => contradiction
  | cons i W =>
    obtain ⟨j,k,rfl⟩ := pair (W := W) (by rw [List.length_cons] at len; omega)
    exact test i (sub (by simp)) j (sub (by simp)) k (sub (by simp)) nd

private theorem isolated (W : List (Fin 13)) (nd : W.Nodup) (len : W.length = 2)
    (sub : W ⊆ high) : (W.map thirteen).sum + 2 ≠ 23 := by
  have test : ∀ i ∈ high, ∀ j ∈ high,
      [i,j].Nodup → ([i,j].map thirteen).sum + 2 ≠ 23 := by decide
  obtain ⟨i,j,rfl⟩ := pair len
  exact test i (sub (by simp)) j (sub (by simp)) nd

def board : Board 13 where
  s := 2
  k := 4
  S := 23
  V := 39
  c := thirteen
  H := high
  Z := [5]
  O := [6,7,8]
  L := [9,10,11,12]
  first := by decide
  second := by decide
  positive := by decide
  budget := by decide
  lenH := by decide
  lenO := by decide
  lenL := by decide
  perm := by exact List.Perm.refl _
  sorted := by decide
  high := by decide
  cz := by decide
  co := by decide
  cl := by decide
  balance := by decide
  few := few
  many := many
  isolated := isolated

private theorem legal {P : List (Fin 13)} (r : board.Route P) :
    ([3,2] : List (Fin 13)).Perm P ∨ [3,1].Perm P ∨ [0,4].Perm P := by
  have test : ∀ i ∈ high, ∀ j ∈ high, [i,j].Nodup →
      (([i,j].map thirteen).sum + 1 = 23 ∨ ([i,j].map thirteen).sum = 23) →
      ([3,2] : List (Fin 13)).Perm [i,j] ∨ [3,1].Perm [i,j] ∨ [0,4].Perm [i,j] := by decide
  obtain ⟨i,j,rfl⟩ := pair r.len
  exact test i (r.sub (by simp)) j (r.sub (by simp)) r.nd r.level

theorem cover : board.Coverage := by
  have first : board.Route [3,2] := ⟨by decide,by decide,by decide,by decide⟩
  have left : board.Route [3,1] := ⟨by decide,by decide,by decide,by decide⟩
  have right : board.Route [0,4] := ⟨by decide,by decide,by decide,by decide⟩
  refine ⟨[3,2],first,?_,?_⟩
  · unfold Board.Primary
    decide
  intro i hi miss
  have test : ∀ j ∈ high, j ∉ ([3,2] : List (Fin 13)) →
      j ∈ ([3,1] : List (Fin 13)) ∨ j ∈ ([0,4] : List (Fin 13)) := by decide
  rcases test i hi miss with h | h
  · exact ⟨[3,1],left,by unfold Board.Regular; decide,h⟩
  exact ⟨[0,4],right,by unfold Board.Regular; decide,h⟩

/-- Test 9 first. If positive try 13 and then 14, otherwise try
17 and its only child 6. Labels in this definition are positions. -/
def forest : Forest 13 :=
  .node 3 (.node 2 .leaf (.node 1 .leaf .empty)) (.node 0 (.node 4 .leaf .empty) .empty)

theorem code : board.Encodes forest := by
  intro P r
  rcases legal r with perm | perm | perm
  · exact ⟨[3,2],[3,2],perm,.take (.take .done),by decide,by decide,by decide,fun _ => by decide⟩
  · refine ⟨[3,1],[3,2,1],perm,.take (.skip (.take .done)),by decide,by decide,by decide,?_⟩
    intro prim
    unfold Board.Primary at prim
    rw [← (perm.map board.c).sum_nat] at prim
    exact False.elim ((by decide : ¬ (([3,1].map board.c).sum + 1 = board.S)) prim)
  · refine ⟨[0,4],[3,0,4],perm,.skip (.take (.take .done)),by decide,by decide,by decide,?_⟩
    intro prim
    unfold Board.Primary at prim
    rw [← (perm.map board.c).sum_nat] at prim
    exact False.elim ((by decide : ¬ (([0,4].map board.c).sum + 1 = board.S)) prim)

end Example

/-- The inclusive thresholds are 24 and 39, and the first total is 24. -/
theorem thirteen_columns :
    AdaptiveMinimum thirteen 24 (voteN thirteen 3 4 23 38) 6 ∧
    TwoBatchMinimum thirteen 24 (voteN thirteen 3 4 23 38) 9 ∧
    Minimum thirteen 24 (voteN thirteen 3 4 23 38) 9 ∧
    PrefixMinimum thirteen 24 (voteN thirteen 3 4 23 38) (List.finRange 13) 9 :=
  Board.exact_costs Example.cover Example.code

#print axioms Example.board
#print axioms Example.cover
#print axioms Example.code
#print axioms thirteen_columns

end Transfers.OrderedGap
