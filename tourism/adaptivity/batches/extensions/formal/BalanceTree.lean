import BalanceCut

/-!
# Capacity prefixes give the most even transcript partition

For any chosen set of inputs, there is a set of the same size reaching
at most as many leaves of any depth-bounded tree as there are different
prefix replies in the original set. The injection and the class labels
are given directly. The tree need not solve a Boolean problem.
-/
namespace Transfers.Balance
variable {m R : Nat} {c base x y : Row m} {Q E : List (Fin m)}
  {P : Row m → Prop} {s : Row m → Row m} {i : Fin m}

def Within (T : Tree m) (c : Row m) (R : Nat) (E : List (Fin m)) (base : Row m) (n : Nat) :=
  ∀ x, OpenRow c R E base x → (T.path x).length ≤ n

structure Image (P : Row m → Prop) (s : Row m → Row m) (c : Row m) (R : Nat)
    (E : List (Fin m)) (base : Row m) (Q : List (Fin m)) (T : Tree m)
    (u tag : Row m → Row m) : Prop where
  valid : ∀ x, P x → OpenRow c R E base (u x)
  stays : ∀ x, P x → P (tag x)
  inject : ∀ x y, P x → P y → u x = u y → s x = s y
  group : ∀ x y, P x → P y → Agree Q (s (tag x)) (s (tag y)) →
    Agree (T.path (u x)) (u x) (u y)

def record (base : Row m) (i : Fin m) (v : Nat) : Row m :=
  fun k => if k = i then v else base k

theorem at_reply {v : Nat} (fresh : i ∉ E) :
    OpenRow c R (i::E) (record base i v) x ↔ OpenRow c R E base x ∧ x i = v := by
  constructor
  · rintro ⟨ok,agree⟩
    refine ⟨⟨ok,?_⟩,?_⟩
    · intro k hk
      have ne : k ≠ i := fun eq => fresh (eq ▸ hk)
      simpa [record,ne] using agree k (List.mem_cons_of_mem _ hk)
    simpa [record] using (agree i List.mem_cons_self).symm
  rintro ⟨⟨ok,agree⟩,eq⟩
  refine ⟨ok,?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with h|h
  · simp [record,h,eq]
  have ne : k ≠ i := fun e => fresh (e ▸ h)
  simpa [record,ne] using agree k h

theorem join {next : Nat → Tree m} {u tag : Row m → Row m} {W : List (Fin m)}
    (fresh : i ∉ E) (cut : Remap P s c R E base Q i W u tag)
    (children : ∀ v, ∃ a b, Image (fun x => P x ∧ u x i = v) u c R (i::E)
      (record base i v) W (next v) a b) :
    ∃ a b, Image P s c R E base Q (.ask i next) a b := by
  let a (v) := Classical.choose (children v)
  let b (v) := Classical.choose (Classical.choose_spec (children v))
  have run (v) : Image (fun x => P x ∧ u x i = v) u c R (i::E)
      (record base i v) W (next v) (a v) (b v) :=
    Classical.choose_spec (Classical.choose_spec (children v))
  let send (x) := a (u x i) x
  let name (x) := tag (b (u x i) x)
  have correct (x) (hx : P x) : OpenRow c R E base (send x) ∧ send x i = u x i :=
    (at_reply fresh).mp ((run _).valid x ⟨hx,rfl⟩)
  have inside (x) (hx : P x) := (run (u x i)).stays x ⟨hx,rfl⟩
  refine ⟨send,name,fun x hx => (correct x hx).1,fun x hx => cut.stays _ (inside x hx).1,?_,?_⟩
  · intro x y hx hy eq
    have h : u x i = u y i := (correct x hx).2.symm.trans
      ((congrFun eq i).trans (correct y hy).2)
    apply cut.inject x y hx hy
    apply (run (u x i)).inject x y ⟨hx,rfl⟩ ⟨hy,h.symm⟩
    unfold send at eq
    rwa [← h] at eq
  intro x y hx hy agree
  obtain ⟨e,sub⟩ := cut.group _ _ (inside x hx).1 (inside y hy).1 agree
  have h : u x i = u y i := (inside x hx).2.symm.trans (e.trans (inside y hy).2)
  have check := (run (u x i)).group x y ⟨hx,rfl⟩ ⟨hy,h.symm⟩
  rw [← h] at sub
  have child := check sub
  intro k hk
  rw [Tree.path,(correct x hx).2] at hk
  rcases List.mem_cons.mp hk with eq|later
  · rw [eq,(correct x hx).2,(correct y hy).2,h]
  unfold send
  rw [← h]
  exact child k later

/-- The result holds inside any subproblem determined by earlier observations. -/
theorem transport (T : Tree m) (top : Top c E Q) (bound : Within T c R E base Q.length)
    (valid : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ u tag, Image P s c R E base Q T u tag := by
  induction T generalizing E Q base P s with
  | leaf b =>
    refine ⟨s,id,valid,fun _ h => h,fun _ _ _ _ e => e,?_⟩
    intro _ _ _ _ _ _ hk
    simp [Tree.path] at hk
  | ask i next ih =>
    by_cases prior : i ∈ E
    · have smaller : Within (next (base i)) c R E base Q.length := by
        intro x hx
        have le := bound x hx
        rw [Tree.path,← hx.2 _ prior,List.length_cons] at le
        omega
      obtain ⟨u,tag,child⟩ := ih (base i) top smaller valid
      refine ⟨u,tag,child.valid,child.stays,child.inject,?_⟩
      intro x y hx hy agree k hk
      have a := (child.valid x hx).2 i prior
      have b := (child.valid y hy).2 i prior
      rw [Tree.path,← a] at hk
      rcases List.mem_cons.mp hk with eq|later
      · rw [eq,← a,b]
      exact child.group _ _ hx hy agree _ later
    by_cases len : 0 < Q.length
    · obtain ⟨W,u,tag,after,cut⟩ := split top len prior valid
      apply join prior cut
      intro v
      apply ih v after
      · intro x hx
        obtain ⟨ok,reply⟩ := (at_reply prior).mp hx
        have le := bound x ok
        rw [Tree.path,List.length_cons,reply] at le
        have := cut.length
        omega
      intro x hx
      exact (at_reply prior).mpr ⟨cut.valid x hx.1,hx.2⟩
    have none (x) (hx : P x) : False := by
      have le := bound _ (valid x hx)
      rw [Tree.path,List.length_cons] at le
      omega
    exact ⟨s,id,valid,fun _ h => h,fun _ _ _ _ e => e,fun x _ hx => (none x hx).elim⟩

/-- For all distinct inputs in any selected set P, the images are distinct.
Prefix agreement of the associated tags implies a common tree transcript. -/
theorem majorization (T : Tree m) (top : Top c [] Q) (bound : T.Within c R Q.length)
    (valid : ∀ x, P x → Feasible c R x) :
    ∃ u tag : Row m → Row m,
      (∀ x, P x → Feasible c R (u x)) ∧ (∀ x, P x → P (tag x)) ∧
      (∀ x y, P x → P y → u x = u y → x = y) ∧
      ∀ x y, P x → P y → Agree Q (tag x) (tag y) →
        Agree (T.path (u x)) (u x) (u y) := by
  have b : Within T c R [] c Q.length := fun x h => bound x h.1
  have v : ∀ x, P x → OpenRow c R [] c (id x) :=
    fun x h => ⟨valid x h,fun _ mem => by simp at mem⟩
  obtain ⟨u,tag,move⟩ := transport T top b v
  exact ⟨u,tag,fun x hx => (move.valid x hx).1,move.stays,move.inject,move.group⟩

#print axioms transport
#print axioms majorization
end Transfers.Balance
