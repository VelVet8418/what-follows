import BalanceOne
import BatchFacts

/-!
# Injecting a nonzero reply class into the zero class

Column b holds R−1. There is a feasible row supported outside the
queried columns and b. This spare row receives the unique point, if
present, whose entire mass was concentrated on the queries together
with b. For all other inputs, transfer the queried mass to b.
-/
namespace Transfers.Balance
variable {m R : Nat} {c x y z : Row m} {Q : List (Fin m)} {b i : Fin m}

/-- A reserved input outside the entire list. -/
structure Spare (c : Row m) (R : Nat) (Q : List (Fin m)) (b : Fin m) (z : Row m) : Prop where
  ok : Feasible c R z
  none : z b = 0
  away : ∀ j ∈ Q, z j = 0

private def collect (b : Fin m) (Q : List (Fin m)) (x : Row m) : Row m :=
  fun j => if j = b then x b + (Q.map x).sum else if j ∈ Q then 0 else x j

private theorem collect_total (nd : Q.Nodup) (out : b ∉ Q) (x : Row m) :
    total (collect b Q x) = total x := by
  apply total_eq_of_partial_sum (List.nodup_cons.mpr ⟨out,nd⟩)
  · intro j hj
    simp at hj
    simp [collect,hj]
  have zero (j) (hj : j ∈ Q) : collect b Q x j = 0 := by
    have ne : j ≠ b := fun e => out (e ▸ hj)
    simp [collect,hj,ne]
  rw [List.map_cons,List.map_cons,List.map_congr_left (g := fun _ => 0) zero]
  simp [collect,List.map_const',List.sum_replicate_nat]

private theorem collected (nd : Q.Nodup) (out : b ∉ Q) (ok : Feasible c R x) :
    x b + (Q.map x).sum ≤ R := by
  have h := total_eq_partial_add (List.nodup_cons.mpr ⟨out,nd⟩) x
  rw [List.map_cons,List.sum_cons,ok.2] at h
  omega

private theorem extreme (nd : Q.Nodup) (out : b ∉ Q) (ok : Feasible c R x)
    (hit : x b + (Q.map x).sum = R) (j) (miss : j ∉ Q) (ne : j ≠ b) : x j = 0 := by
  have h := total_eq_partial_add (List.nodup_cons.mpr
    ⟨show j ∉ b::Q by simp [ne,miss],List.nodup_cons.mpr ⟨out,nd⟩⟩) x
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ok.2,hit] at h
  omega

def clearReplies (b : Fin m) (Q : List (Fin m)) (R : Nat) (z x : Row m) : Row m :=
  if x b + (Q.map x).sum = R then z else collect b Q x

theorem clear_ok (mass : c b + 1 = R) (nd : Q.Nodup) (out : b ∉ Q)
    (sp : Spare c R Q b z) (hx : Feasible c R x) :
    Feasible c R (clearReplies b Q R z x) ∧ Agree Q z (clearReplies b Q R z x) := by
  unfold clearReplies
  split
  · exact ⟨sp.ok,refl _ _⟩
  rename_i miss
  refine ⟨⟨?_,(collect_total nd out x).trans hx.2⟩,?_⟩
  · intro j
    by_cases eq : j = b
    · subst j
      have := collected nd out hx
      simp only [collect,↓reduceIte]
      omega
    have := hx.1 j
    simp only [collect,eq,↓reduceIte]
    split <;> omega
  intro j hj
  have ne : j ≠ b := fun e => out (e ▸ hj)
  simp [sp.away j hj,collect,ne,hj]

private theorem mass_positive (sp : Spare c R Q b z) (diff : ¬Agree Q z x) :
    0 < (Q.map x).sum := by
  apply Nat.pos_of_ne_zero
  intro eq
  apply diff
  intro j hj
  have le := Batch.cell_le_mass x hj
  rw [sp.away j hj]
  omega

theorem clear_inj (nd : Q.Nodup) (out : b ∉ Q)
    (sp : Spare c R Q b z) (hx : Feasible c R x) (hy : Feasible c R y)
    (agree : Agree Q x y) (diff : ¬Agree Q z x)
    (same : clearReplies b Q R z x = clearReplies b Q R z y) : x = y := by
  have common := List.map_congr_left agree
  have eq := congrArg (fun L : List Nat => L.sum) common
  have pos := mass_positive sp diff
  have hb := congrFun same b
  unfold clearReplies at same hb
  by_cases xfull : x b + (Q.map x).sum = R
  · rw [ite_eq_left xfull] at hb
    by_cases yfull : y b + (Q.map y).sum = R
    · funext j
      by_cases mem : j ∈ Q
      · exact agree j mem
      by_cases ne : j = b
      · subst j
        omega
      exact (extreme nd out hx xfull j mem ne).trans (extreme nd out hy yfull j mem ne).symm
    rw [ite_eq_right yfull,sp.none] at hb
    simp only [collect,↓reduceIte] at hb
    omega
  rw [ite_eq_right xfull] at hb
  by_cases yfull : y b + (Q.map y).sum = R
  · rw [ite_eq_left yfull,sp.none] at hb
    simp only [collect,↓reduceIte] at hb
    omega
  rw [ite_eq_right xfull,ite_eq_right yfull] at same
  rw [ite_eq_right yfull] at hb
  simp only [collect,↓reduceIte] at hb
  funext j
  by_cases mem : j ∈ Q
  · exact agree j mem
  by_cases ne : j = b
  · subst j
    omega
  simpa [collect,mem,ne] using congrFun same j

#print axioms clear_ok
#print axioms clear_inj
end Transfers.Balance
