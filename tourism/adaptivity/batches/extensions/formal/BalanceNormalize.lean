import BalanceZero

/-!
# Reserving one zero transcript and freeing a singleton

Given any nonempty selection of rows whose query transcripts do not
exhaust the possible ones, replace rows injectively, without splitting
any selected class. Include a zero transcript and avoid the row with all
mass on i. The labels of the decision problem do not enter this step.
-/
namespace Transfers.Balance
open scoped Classical
variable {m R k : Nat} {c x y z a w : Row m} {Q : List (Fin m)}
  {b i : Fin m} {P : Row m → Prop}

/-- There are strictly more than k attainable transcripts. -/
def More (c : Row m) (R : Nat) (Q : List (Fin m)) (k : Nat) :=
  ∀ boxes : List (Row m), boxes.length ≤ k →
    ∃ w, Feasible c R w ∧ ∀ y ∈ boxes, ¬ Agree Q y w

structure Normal (P : Row m → Prop) (c : Row m) (R : Nat)
    (Q : List (Fin m)) (i : Fin m) (z : Row m) (f : Row m → Row m) : Prop where
  ok : ∀ x, P x → Feasible c R (f x)
  avoids : ∀ x, P x → f x ≠ all_at i R
  inj : ∀ x y, P x → P y → f x = f y → x = y
  same : ∀ x y, P x → P y → Agree Q x y → Agree Q (f x) (f y)
  zero : ∃ x, P x ∧ Agree Q z (f x)

private theorem isolated (mass : c b + 1 = R) (mem : i ∈ Q) (hx : Feasible c R x)
    (same : Agree Q x (all_at i R)) : x = all_at i R := by
  apply Classical.byContradiction
  intro off
  have := small_elsewhere (Nat.le_of_eq mass.symm) hx off
  have eq := same i mem
  simp only [all_at,↓reduceIte] at eq
  omega

private theorem fresh_zero (mass : c b + 1 = R) (nd : Q.Nodup) (out : b ∉ Q)
    (mem : i ∈ Q) (sp : Spare c R Q b z)
    (valid : ∀ x, P x → Feasible c R x)
    (nozero : ∀ x, P x → ¬Agree Q z x)
    (ha : P a) (prefer : P (all_at i R) → a = all_at i R) :
    ∃ f, Normal P c R Q i z f := by
  let f (x) := if Agree Q a x then clearReplies b Q R z x else x
  have target (x) (hx : P x) := clear_ok mass nd out sp (valid x hx)
  have sends (x) (hx : P x) (eq : Agree Q a x) : Agree Q z (f x) := by
    unfold f
    rw [ite_eq_left eq]
    exact (target x hx).2
  have unchanged (x) (off : ¬Agree Q a x) : f x = x := ite_eq_right off
  refine ⟨f,?_,?_,?_,?_,a,ha,sends a ha (refl _ _)⟩
  · intro x hx
    unfold f
    split
    · exact (target x hx).1
    exact valid x hx
  · intro x hx eq
    by_cases move : Agree Q a x
    · have h := sends x hx move i mem
      rw [eq,sp.away i mem] at h
      simp [all_at] at h
      omega
    rw [unchanged x move] at eq
    subst x
    exact move (by rw [prefer hx]; exact refl _ _)
  · intro x y hx hy eq
    by_cases left : Agree Q a x
    · by_cases right : Agree Q a y
      · apply clear_inj nd out sp (valid x hx) (valid y hy) (trans (sym left) right) (nozero x hx)
        simpa only [f,ite_eq_left left,ite_eq_left right] using eq
      have h := sends x hx left
      rw [eq,unchanged y right] at h
      exact False.elim (nozero y hy h)
    by_cases right : Agree Q a y
    · have h := sends y hy right
      rw [← eq,unchanged x left] at h
      exact False.elim (nozero x hx h)
    exact (unchanged x left).symm.trans (eq.trans (unchanged y right))
  intro x y hx hy eq
  by_cases left : Agree Q a x
  · exact trans (sym (sends x hx left)) (sends y hy (trans left eq))
  rw [unchanged x left,unchanged y (fun h => left (trans h (sym eq)))]
  exact eq

private theorem keep_zero (mass : c b + 1 = R) (mem : i ∈ Q) (sp : Spare c R Q b z)
    (valid : ∀ x, P x → Feasible c R x)
    (empty : ¬P w) (possible : Feasible c R w) (ha : P a) (zero : Agree Q z a) :
    ∃ f, Normal P c R Q i z f := by
  let e := all_at i R
  let f (x) := if x = e then w else x
  have off : a ≠ e := by
    intro eq
    have h := zero i mem
    rw [eq,sp.away i mem] at h
    simp only [e,all_at,↓reduceIte] at h
    omega
  refine ⟨f,?_,?_,?_,?_,a,ha,by simpa only [f,ite_eq_right off] using zero⟩
  · intro x hx
    unfold f
    split
    · exact possible
    exact valid x hx
  · intro x hx eq
    by_cases move : x = e
    · have we : w = e := by simpa only [f,ite_eq_left move] using eq
      exact empty ((move.trans we.symm) ▸ hx)
    exact move (by simpa only [f,ite_eq_right move] using eq)
  · intro x y hx hy eq
    by_cases left : x = e
    · by_cases right : y = e
      · exact left.trans right.symm
      have h : w = y := by simpa only [f,ite_eq_left left,ite_eq_right right] using eq
      exact False.elim (empty (h.symm ▸ hy))
    by_cases right : y = e
    · have h : x = w := by simpa only [f,ite_eq_left right,ite_eq_right left] using eq
      exact False.elim (empty (h ▸ hx))
    simpa only [f,ite_eq_right left,ite_eq_right right] using eq
  intro x y hx hy agree
  by_cases left : x = e
  · have right : y = e := isolated mass mem (valid y hy) (by rw [← show x = all_at i R from left]; exact sym agree)
    rw [left,right]
    exact refl _ _
  have right : y ≠ e := fun eq => left (isolated mass mem (valid x hx)
    (by rw [← show y = all_at i R from eq]; exact agree))
  simpa only [f,ite_eq_right left,ite_eq_right right] using agree

theorem normalize (mass : c b + 1 = R) (nd : Q.Nodup) (out : b ∉ Q)
    (mem : i ∈ Q) (sp : Spare c R Q b z)
    (valid : ∀ x, P x → Feasible c R x) (nonempty : ∃ x, P x)
    (unused : ∃ w, Feasible c R w ∧ ¬ P w) :
    ∃ f, Normal P c R Q i z f := by
  by_cases has : ∃ a, P a ∧ Agree Q z a
  · obtain ⟨a,ha,zero⟩ := has
    obtain ⟨w,hw,empty⟩ := unused
    exact keep_zero mass mem sp valid empty hw ha zero
  have none (x) (hx : P x) : ¬ Agree Q z x := fun h => has ⟨x,hx,h⟩
  by_cases hit : P (all_at i R)
  · exact fresh_zero mass nd out mem sp valid none hit (fun _ => rfl)
  obtain ⟨a,ha⟩ := nonempty
  exact fresh_zero mass nd out mem sp valid none ha (fun h => (hit h).elim)

#print axioms normalize
end Transfers.Balance
