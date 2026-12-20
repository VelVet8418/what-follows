import TriPrefix

/-!
# The second query is a function of the first answers

Use the omitted column whenever it separates the decisions. If it
does not, the boundary column works on the entire answer class.
-/

namespace Transfers

variable {m d R : Nat} {c : Row m} {f : Row m → Bool} {order E : List (Fin m)}
  {p b : Fin m}

namespace ThreePeakBoundaryPlan

/-- This specification is extensional. No running-time bound on the
    separation test is needed for the query bound. -/
noncomputable def next (c : Row m) (R : Nat) (f : Row m → Bool)
    (E : List (Fin m)) (p b : Fin m) (answers : List Nat) : List (Fin m) := by
  classical
  exact if SecondSufficient c R f (E.erase b) answers [b] then [b] else [p]

theorem singleton (answers : List Nat) :
    next c R f E p b answers = [b] ∨ next c R f E p b answers = [p] := by
  unfold next
  split <;> simp

theorem sufficient (choice : BatchChoice c R f E p b) (answers : List Nat) :
    SecondSufficient c R f (E.erase b) answers (next c R f E p b answers) := by
  unfold next
  split
  · assumption
  rename_i no
  intro y z hy hz ay az eq
  rcases choice y hy with ask | ask
  · apply False.elim
    apply no
    exact fun x w hx hw ax aw e => ask x w hx hw
      (answers_eq_iff.mp (ax.trans ay.symm)) (answers_eq_iff.mp (aw.trans ay.symm))
      (e b List.mem_cons_self)
  exact ask y z hy hz (fun _ _ => rfl) (answers_eq_iff.mp (az.trans ay.symm))
    (eq p List.mem_cons_self)

/-- The first list has d+1 columns. The second list always has one,
    including on any transcript that cannot occur. -/
theorem strategy (plan : ThreePeakBoundaryPlan c R f order d) :
    ∃ E p L b, order = E ++ p :: L ∧ E.length = d + 2 ∧ b ∈ E.take 5 ∧
      (E.erase b).length = d + 1 ∧ ∃ second : List Nat → List (Fin m),
        ∀ answers, (second answers = [b] ∨ second answers = [p]) ∧
          SecondSufficient c R f (E.erase b) answers (second answers) := by
  obtain ⟨E,p,L,b,split,len,_,hb,choice⟩ := plan
  have inE : b ∈ E := (List.take_sublist ..).subset hb
  exact ⟨E,p,L,b,split,len,hb,by rw [List.length_erase_of_mem inE,len]; omega,
    next c R f E p b,fun ans => ⟨singleton ans,sufficient choice ans⟩⟩

theorem cost (plan : ThreePeakBoundaryPlan c R f order d) :
    TwoBatchAtMost c R f (d + 2) := by
  obtain ⟨E,p,L,b,_,_,_,len,second,works⟩ := plan.strategy
  refine ⟨E.erase b,second,?_⟩
  intro x _
  obtain ⟨one,decides⟩ := works ((E.erase b).map x)
  refine ⟨?_,decides⟩
  rcases one with eq | eq <;> rw [len,eq,List.length_singleton] <;> omega

#print axioms sufficient
#print axioms strategy
#print axioms cost

end ThreePeakBoundaryPlan
end Transfers
