import BalanceSharp

/-!
# The exact cost of requiring a correct decision

For k strictly between zero and the number of possible prefix answers,
requiring correctness raises the minimum sum of the k largest leaf sizes
by exactly one. At k = 0 and beyond the last prefix class the cost is zero.
The same fixed tree realizes all these bounds.
-/
namespace Transfers.Balance
open scoped Classical
variable {m R k n : Nat} {c z : Row m} {H Q : List (Fin m)} {b i : Fin m}
  {f : Row m → Bool}

theorem saturated (done : ¬ More c R Q k)
    {read : Row m → List (Fin m)} (fit : Fits (Feasible c R) read k n) :
    Fits (Feasible c R) (fun _ => Q) k n := by
  unfold More at done
  have reach : ∃ boxes : List (Row m), boxes.length ≤ k ∧
      ∀ x, Feasible c R x → ∃ y ∈ boxes, Agree Q y x := by
    apply Classical.byContradiction
    intro deny
    apply done
    intro boxes few
    apply Classical.byContradiction
    intro none
    apply deny
    refine ⟨boxes,few,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro miss
    exact none ⟨x,hx,fun y hy h => miss ⟨y,hy,h⟩⟩
  obtain ⟨boxes,short,all⟩ := reach
  obtain ⟨rows,_,nd,len,_,_,ok,_⟩ := fit
  obtain ⟨names,few,sub,rep⟩ := representatives id Q rows boxes
  refine ⟨rows,names,nd,len,Nat.le_trans few short,sub,ok,?_⟩
  intro x hx
  obtain ⟨z,hz,agree⟩ := all x (ok x hx)
  exact rep z hz x hx agree

theorem no_boxes {read : Row m → List (Fin m)}
    (fit : Fits (Feasible c R) read 0 n) : n = 0 := by
  obtain ⟨rows,boxes,_,len,few,_,_,cover⟩ := fit
  have empty : boxes = [] := List.length_eq_zero_iff.mp (by omega)
  cases rows with
  | nil => simpa using len
  | cons x rest =>
    obtain ⟨y,hy,_⟩ := cover x List.mem_cons_self
    simp [empty] at hy

noncomputable def charge (c : Row m) (R : Nat) (Q : List (Fin m)) (k : Nat) : Nat :=
  if 0 < k ∧ More c R Q k then 1 else 0

/-- A single correct list realizes the constrained optimum for every k.
Each implication out of the prefix continues to hold for every correct
tree. Conversely we can read the threshold back from that one list. -/
theorem exact_price (mass : c b+1 = R) (big : R ≤ c i)
    (top : Top c [] H) (high : ∀ j ∈ H, c b < c j)
    (plus : Top c [] (i::H)) (mixed : ZeroMixed c R b f)
    (works : Sufficient c R f (b::H)) (sp : Spare c R (i::H) b z) :
    ∃ A : Tree m, A.Solves c R f ∧ (∀ x, A.path x = b::H) ∧ A.Within c R (i::H).length ∧
      (∀ T : Tree m, T.Solves c R f → T.Within c R (i::H).length →
        ∀ k n, Fits (Feasible c R) A.path k n → Fits (Feasible c R) T.path k n) ∧
      ∀ k n, Fits (Feasible c R) (fun _ => i::H) k n ↔
        Fits (Feasible c R) A.path k (n + charge c R (i::H) k) := by
  have ne : b ≠ i := by intro eq; subst i; omega
  have away : b ∉ i::H := by
    simp only [List.mem_cons,ne,false_or]
    exact fun h => Nat.lt_irrefl _ (high _ h)
  obtain ⟨A,ok,paths,opt,limits⟩ := sandwich ne (Nat.le_of_eq mass.symm) top high plus
    (by omega) mixed works
  have depth : A.Within c R (i::H).length := fun x _ => by simp [paths]
  refine ⟨A,ok,paths,depth,opt,?_⟩
  intro k n
  unfold charge
  split
  · rename_i pay
    rw [show A.path = fun _ => b::H from funext paths]
    exact (exact_shift mass big plus.nd away sp pay.1 pay.2).symm
  rename_i free
  rw [Nat.add_zero]
  refine ⟨(limits k n).1,?_⟩
  intro fit
  by_cases pos : 0 < k
  · exact saturated (fun more => free ⟨pos,more⟩) fit
  have eq : k = 0 := by omega
  subst k
  rw [no_boxes fit]
  exact ⟨[],[],by simp⟩

#print axioms saturated
#print axioms exact_price

end Transfers.Balance
