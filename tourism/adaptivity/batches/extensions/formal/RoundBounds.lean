import RoundPeaks

/-!
# A streaming certificate for terminal nodes

Record the top-three scores of the known positions. With remaining mass r,
a final triple either uses no new position, or gets at most the best two
known entries plus r. A second upper bound fills every remaining position
to capacity. Both bounds hold for either row, in any order of queries.
-/
namespace Transfers.Rounds
variable {m : Nat} {L : List (Fin m)} {i : Fin m} {x c : Row m}
  {p q : Scores} {a b : Nat}

def walk (x : Row m) (L : List (Fin m)) (p : Scores) : Scores :=
  L.foldr (fun j s => push (x j) s) p

theorem commute (a b : Nat) (p : Scores) :
    push a (push b p) = push b (push a p) := by
  simp only [push,Scores.mk.injEq]
  constructor
  · omega
  constructor <;> omega

theorem walk_push (x : Row m) (L : List (Fin m)) (p : Scores) (v : Nat) :
    walk x L (push v p) = push v (walk x L p) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change push (x j) (walk x L (push v p)) = push v (push (x j) (walk x L p))
    rw [ih,commute]

theorem walk_move (x : Row m) (p : Scores) (mem : i ∈ L) :
    walk x L p = walk x (L.erase i) (push (x i) p) := by
  induction L with
  | nil => simp at mem
  | cons j L ih =>
    by_cases eq : j = i
    · subst j
      rw [List.erase_cons_head,walk_push]
      rfl
    rw [List.erase_cons_tail (by simp [eq] : ¬(j == i) = true)]
    exact congrArg (push (x j)) (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)))

theorem walk_cap (le : ∀ j, x j ≤ c j) (L : List (Fin m)) (p : Scores) :
    (walk x L p).one ≤ (walk c L p).one ∧
    (walk x L p).two ≤ (walk c L p).two ∧
    (walk x L p).three ≤ (walk c L p).three := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons j L ih =>
    have := le j
    simp only [walk,List.foldr_cons,push] at ih ⊢
    omega

def Sorted (p : Scores) := p.one ≤ p.two ∧ p.two ≤ p.three

theorem Sorted.step (h : Sorted p) (v : Nat) : Sorted (push v p) := by
  simp only [Sorted,push] at h ⊢
  omega

theorem walk_mass (stable : Sorted p) (x : Row m) (L : List (Fin m)) :
    p.three ≤ (walk x L p).three ∧
    (walk x L p).three ≤ max p.three (p.two+(L.map x).sum) := by
  induction L generalizing p with
  | nil =>
    simp [walk,Nat.le_max_left]
  | cons j L ih =>
    have step := ih (stable.step (x j))
    rw [walk_push] at step
    change p.three ≤ (push (x j) (walk x L p)).three ∧
      (push (x j) (walk x L p)).three ≤ _
    simp only [Sorted,push,List.map_cons,List.sum_cons] at step stable ⊢
    omega

def ceiling (c : Row m) (L : List (Fin m)) (p : Scores) (r : Nat) :=
  min (max p.three (p.two+r)) (walk c L p).three

theorem ceiling_ok (stable : Sorted p) (le : ∀ j, x j ≤ c j)
    (mass : (L.map x).sum = a) : (walk x L p).three ≤ ceiling c L p a := by
  rw [ceiling,← mass]
  exact Nat.le_min.mpr ⟨(walk_mass stable x L).2, (walk_cap le L p).2.2⟩

#print axioms walk_move
#print axioms ceiling_ok
end Transfers.Rounds
