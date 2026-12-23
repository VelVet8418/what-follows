import TwoBatch

/-!
# An arbitrary number of lists

At each stage a list is chosen before any of its replies are seen.
Repeated queries count and empty lists are allowed. Only states reached
by feasible inputs constrain the answers. One list agrees with fixed
queries, two agree with TwoBatchAtMost, and d lists at cost d agree
with the original adaptive model.
-/
namespace Transfers.Rounds
variable {m a b d e R : Nat} {P Q : Row m → Prop} {f : Row m → Bool} {c : Row m}

def Same (P : Row m → Prop) (f : Row m → Bool) : Prop :=
  ∀ x y, P x → P y → f x = f y

def after (P : Row m → Prop) (q : List (Fin m)) (vs : List Nat) (x : Row m) :=
  P x ∧ q.map x = vs

def Can : Nat → (Row m → Prop) → (Row m → Bool) → Nat → Prop
  | 0, P, f, _ => Same P f
  | a+1, P, f, d => ∃ q : List (Fin m), q.length ≤ d ∧
      ∀ vs, Can a (after P q vs) f (d-q.length)

def AtMost (c : Row m) (R : Nat) (f : Row m → Bool) (a d : Nat) :=
  Can a (Feasible c R) f d

def MinimumCost (c : Row m) (R : Nat) (f : Row m → Bool) (a d : Nat) :=
  AtMost c R f a d ∧ ∀ e, AtMost c R f a e → d ≤ e

theorem Can.weaken (ok : Can a P f d) (sub : ∀ x, Q x → P x) (le : d ≤ e) :
    Can a Q f e := by
  induction a generalizing P Q d e with
  | zero => exact fun x y hx hy => ok _ _ (sub _ hx) (sub _ hy)
  | succ a ih =>
    obtain ⟨q,len,run⟩ := ok
    exact ⟨q,Nat.le_trans len le,fun vs => ih (run vs)
      (fun x hx => ⟨sub x hx.1,hx.2⟩) (Nat.sub_le_sub_right le _)⟩

theorem Can.extra (ok : Can a P f d) : Can (a+1) P f d := by
  exact ⟨[],Nat.zero_le _,fun vs => ok.weaken (fun _ hx => hx.1) (Nat.le_refl _)⟩

theorem Can.more (ok : Can a P f d) (le : a ≤ b) : Can b P f d := by
  induction le with
  | refl => exact ok
  | step _ ih => exact ih.extra

theorem Same.can (ok : Same P f) : Can a P f d :=
  Can.more (a := 0) (d := d) ok (Nat.zero_le _)

theorem first (mixed : ¬Same P f) (ok : Can (a+1) P f d) :
    ∃ q : List (Fin m), q ≠ [] ∧ q.length ≤ d ∧
      ∀ vs, Can a (after P q vs) f (d-q.length) := by
  induction a with
  | zero =>
    obtain ⟨q,len,run⟩ := ok
    by_cases empty : q = []
    · subst q
      exact False.elim (mixed (fun x y hx hy => run [] x y ⟨hx,rfl⟩ ⟨hy,rfl⟩))
    exact ⟨q,empty,len,run⟩
  | succ a ih =>
    obtain ⟨q,len,run⟩ := ok
    by_cases empty : q = []
    · subst q
      obtain ⟨s,positive,h,best⟩ := ih ((run []).weaken (fun _ hx => ⟨hx,rfl⟩) (Nat.le_refl _))
      exact ⟨s,positive,h,fun vs => (best vs).extra⟩
    exact ⟨q,empty,len,run⟩

theorem one : Can 1 P f d ↔ ∃ q : List (Fin m), q.length ≤ d ∧
    ∀ x y, P x → P y → Agree q x y → f x = f y := by
  constructor
  · rintro ⟨q,len,eq⟩
    exact ⟨q,len,fun x y hx hy same => eq (q.map y) x y
      ⟨hx,answers_eq_iff.mpr same⟩ ⟨hy,rfl⟩⟩
  rintro ⟨q,len,eq⟩
  exact ⟨q,len,fun _ x y hx hy => eq x y hx.1 hy.1 (answers_eq_iff.mp (hx.2.trans hy.2.symm))⟩

theorem fixed : AtMost c R f 1 d ↔ ∃ q : List (Fin m), q.length ≤ d ∧ Sufficient c R f q :=
  one

theorem two : AtMost c R f 2 d ↔ TwoBatchAtMost c R f d := by
  rw [two_batch_iff]
  constructor
  · rintro ⟨q,len,run⟩
    refine ⟨q,fun x _ => ?_⟩
    obtain ⟨s,bound,works⟩ := one.mp (run (q.map x))
    exact ⟨s,by omega,fun y z hy hz ay az => works y z
      ⟨hy,answers_eq_iff.mpr ay⟩ ⟨hz,answers_eq_iff.mpr az⟩⟩
  rintro ⟨q,run⟩
  by_cases nonempty : ∃ x, Feasible c R x
  · obtain ⟨x,hx⟩ := nonempty
    obtain ⟨s,len,_⟩ := run x hx
    refine ⟨q,by omega,?_⟩
    intro vs
    apply one.mpr
    by_cases attained : ∃ y, after (Feasible c R) q vs y
    · obtain ⟨y,hy,eq⟩ := attained
      obtain ⟨t,h,good⟩ := run y hy
      refine ⟨t,by omega,?_⟩
      intro z w hz hw
      exact good z w hz.1 hw.1 (answers_eq_iff.mp (hz.2.trans eq.symm))
        (answers_eq_iff.mp (hw.2.trans eq.symm))
    exact ⟨[],Nat.zero_le _,fun z _ hz => False.elim (attained ⟨z,hz⟩)⟩
  exact Same.can (fun x _ hx => False.elim (nonempty ⟨x,hx⟩))

#print axioms first
#print axioms fixed
#print axioms two
end Transfers.Rounds
