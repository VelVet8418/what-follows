import RoundModel

/-!
# Equivalence with the usual adaptive model

A whole list can be unfolded into a chain of individual queries.
Conversely, run an arbitrary depth-d tree with at most d singleton lists.
-/
namespace Transfers.Rounds
variable {m a d e R : Nat} {P Q : Row m → Prop} {f : Row m → Bool} {c : Row m}

def Seq (P : Row m → Prop) (f : Row m → Bool) (d : Nat) :=
  ∃ T : Tree m, ∀ x, P x → T.eval x = f x ∧ (T.path x).length ≤ d

def reply (P : Row m → Prop) (i : Fin m) (v : Nat) (x : Row m) :=
  P x ∧ x i = v

theorem Seq.weaken (ok : Seq P f d) (sub : ∀ x, Q x → P x) (le : d ≤ e) :
    Seq Q f e := by
  obtain ⟨T,run⟩ := ok
  exact ⟨T,fun x hx => ⟨(run x (sub x hx)).1,Nat.le_trans (run x (sub x hx)).2 le⟩⟩

theorem Seq.ask (i : Fin m) (next : ∀ v, Seq (reply P i v) f d) : Seq P f (d+1) := by
  refine ⟨.ask i (fun v => Classical.choose (next v)),?_⟩
  intro x hx
  have := Classical.choose_spec (next (x i)) x ⟨hx,rfl⟩
  rw [Tree.eval,Tree.path,List.length_cons]
  exact ⟨this.1,Nat.succ_le_succ this.2⟩

theorem Seq.prefix (q : List (Fin m)) (len : q.length ≤ d)
    (next : ∀ vs, Seq (after P q vs) f (d-q.length)) : Seq P f d := by
  induction q generalizing P d with
  | nil => exact (next []).weaken (fun _ h => ⟨h,rfl⟩) (Nat.le_refl _)
  | cons i s ih =>
    rw [List.length_cons] at len
    cases d with
    | zero => omega
    | succ d =>
      refine Seq.ask i (fun v => ih (Nat.le_of_succ_le_succ len) ?_)
      intro vs
      refine (next (v::vs)).weaken ?_ ?_
      · rintro x ⟨⟨hx,h⟩,rest⟩
        exact ⟨hx,by simp only [List.map_cons,h,rest]⟩
      rw [List.length_cons]
      omega

theorem Same.seq (same : Same P f) : Seq P f d := by
  by_cases some : ∃ z, P z
  · obtain ⟨z,hz⟩ := some
    exact ⟨.leaf (f z),fun x hx => ⟨same z x hz hx,Nat.zero_le _⟩⟩
  exact ⟨.leaf true,fun x hx => False.elim (some ⟨x,hx⟩)⟩

theorem Can.seq (ok : Can a P f d) : Seq P f d := by
  induction a generalizing P d with
  | zero => exact Same.seq ok
  | succ a ih =>
    obtain ⟨q,len,run⟩ := ok
    exact Seq.prefix q len (fun vs => ih (run vs))

theorem Seq.can (ok : Seq P f d) : Can d P f d := by
  obtain ⟨T,run⟩ := ok
  induction T generalizing P d with
  | leaf w =>
    have same : Same P f := fun x y hx hy => (run x hx).1.symm.trans (run y hy).1
    exact same.can
  | ask i next ih =>
    cases d with
    | zero =>
      intro x _ hx
      have := (run x hx).2
      simp [Tree.path] at this
    | succ d =>
      have good (v : Nat) : Can d (reply P i v) f d := by
        apply ih v
        rintro x ⟨hx,h⟩
        have out := run x hx
        rw [Tree.eval,Tree.path,h,List.length_cons] at out
        exact ⟨out.1,Nat.le_of_succ_le_succ out.2⟩
      refine ⟨[i],by simp,?_⟩
      intro vs
      refine (good (vs.headD 0)).weaken ?_ (by simp)
      rintro x ⟨hx,h⟩
      exact ⟨hx,by simp [← h]⟩

theorem adaptive : AtMost c R f d d ↔ AdaptiveAtMost c R f d := by
  constructor
  · intro ok
    obtain ⟨T,run⟩ := Can.seq ok
    exact ⟨T,fun x hx => (run x hx).1,fun x hx => (run x hx).2⟩
  rintro ⟨T,ok,depth⟩
  exact Seq.can ⟨T,fun x hx => ⟨ok x hx,depth x hx⟩⟩

theorem split_single (ok : Seq P f (d+1)) (mixed : ¬Same P f) :
    ∃ i, ∀ v, Seq (reply P i v) f d := by
  obtain ⟨T,run⟩ := ok
  cases T with
  | leaf _ => exact False.elim (mixed (fun x y hx hy => (run x hx).1.symm.trans (run y hy).1))
  | ask i next =>
    refine ⟨i,fun v => ⟨next v,?_⟩⟩
    rintro x ⟨hx,h⟩
    have out := run x hx
    rw [Tree.eval,Tree.path,h,List.length_cons] at out
    exact ⟨out.1,Nat.le_of_succ_le_succ out.2⟩

theorem depth_zero : Seq P f 0 ↔ Same P f := ⟨Seq.can, Same.seq⟩

#print axioms Can.seq
#print axioms Seq.can
#print axioms adaptive
end Transfers.Rounds
