import Top
import ScheduleTools

/-!
# Integer mass on a list of columns

Each coordinate can take an integer in a prescribed interval. Every
integer between the two endpoint sums is attainable. The row stays fixed
away from the list. Equal sums on the list then imply equal sums on any
larger set of columns.
-/

namespace Transfers

variable {m : Nat} {U V : List (Fin m)} {c x y : Row m}

theorem mass_sum_le (le : ∀ a ∈ U, x a ≤ y a) : (U.map x).sum ≤ (U.map y).sum := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons a U ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (le a List.mem_cons_self)
      (ih (fun b hb => le b (List.mem_cons_of_mem a hb)))

theorem mass_other_sum (bound : ∀ a ∈ U, x a ≤ c a) :
    (U.map x).sum + (U.map (other c x)).sum = (U.map c).sum := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have cell : x a + other c x a = c a := Nat.add_sub_of_le (bound a List.mem_cons_self)
    have tail := ih (fun b hb => bound b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- On the first coordinate take its lower bound or just enough to leave
a feasible sum for the tail, whichever is larger. -/
theorem allocate_bounded (nd : U.Nodup) (z lo hi : Row m) (n : Nat)
    (ok : ∀ a ∈ U, lo a ≤ hi a) (lower : (U.map lo).sum ≤ n)
    (upper : n ≤ (U.map hi).sum) :
    ∃ y : Row m, (U.map y).sum = n ∧ (∀ a ∈ U, lo a ≤ y a ∧ y a ≤ hi a) ∧
      ∀ a, a ∉ U → y a = z a := by
  induction U generalizing n with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.le_zero] at upper
    exact ⟨z, upper.symm, by simp, fun _ _ => rfl⟩
  | cons a U ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have cell := ok a List.mem_cons_self
    have rest : ∀ b ∈ U, lo b ≤ hi b := fun b hb => ok b (List.mem_cons_of_mem a hb)
    have totals := mass_sum_le rest
    simp only [List.map_cons, List.sum_cons] at lower upper
    let v := max (lo a) (n - (U.map hi).sum)
    have range : lo a ≤ v ∧ v ≤ hi a ∧ v ≤ n := by unfold v; omega
    obtain ⟨x, sum, bounded, off⟩ :=
      ih nd' (n - v) rest (by unfold v; omega) (by unfold v; omega)
    let y : Row m := fun b => if b = a then v else x b
    have head : y a = v := by simp [y]
    have tail : ∀ b ∈ U, y b = x b := by
      intro b hb
      have ba : b ≠ a := fun e => fresh (e ▸ hb)
      simp [y, ba]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, head, List.map_congr_left tail, sum]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [head]
        exact ⟨range.1, range.2.1⟩
      · rw [tail b hb]
        exact bounded b hb
    · intro b hb
      rw [List.mem_cons, not_or] at hb
      simp [y, hb.1, off b hb.2]

theorem sum_on_superset (nd : U.Nodup) (ndV : V.Nodup) (sub : U ⊆ V)
    (off : ∀ a, a ∉ U → x a = y a) (eq : (U.map x).sum = (U.map y).sum) :
    (V.map x).sum = (V.map y).sum := by
  have totals := total_eq_of_partial_sum nd off eq
  have outside : ∀ a ∈ (List.finRange m).filter (fun a => !decide (a ∈ V)),
      x a = y a := by
    intro a ha
    have miss : a ∉ V := by simpa using ha
    exact off a fun hu => miss (sub hu)
  rw [total_eq_partial_add ndV x, total_eq_partial_add ndV y,
    List.map_congr_left outside] at totals
  exact Nat.add_right_cancel totals

#print axioms mass_sum_le
#print axioms mass_other_sum
#print axioms allocate_bounded
#print axioms sum_on_superset

end Transfers
