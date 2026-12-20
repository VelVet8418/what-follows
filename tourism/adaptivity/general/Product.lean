import Strategies

/-!
# Independent reply rules on disjoint groups

Each unfinished play can use either of its two outcomes. When a question
is asked at the last pair of free positions, commit to the first outcome
on that group. A second play may continue independently. If varying either
unfinished group alone can reverse the decision, their costs add.
-/

namespace Transfers

variable {m : Nat} {c z : Row m} {R d : Nat} {f : Row m → Bool}
variable {B W : List (Fin m)} {P Q : Row m → Row m → Prop}
variable {X Y : Row m → Prop} {s t : Nat}

/-- An active group has one fewer mandatory questions than its free places.
    A committed group is restricted to its first outcome. -/
private inductive Stage (P : Row m → Row m → Prop) : Nat → (Row m → Prop) → Prop where
  | active {U : List (Fin m)} {r : Row m} (p : Plays U r P) :
      Stage P (U.length - 1) (fun x => ∀ k, k ∉ U → x k = r k)
  | fixed {x y : Row m} (h : P x y) : Stage P 0 (fun w => w = x)

private theorem Stage.options (g : Stage P s X) :
    ∃ x y, P x y ∧ X x ∧ (0 < s → X y) := by
  cases g with
  | active p =>
    obtain ⟨x, y, h, off⟩ := p.completions
    exact ⟨x, y, h, fun k hk => (off k hk).1, fun _ k hk => (off k hk).2⟩
  | fixed h => exact ⟨_, _, h, rfl, by intro h; omega⟩

/-- Any question has a consistent continuation losing at most one step. -/
private theorem Stage.reply (g : Stage P s X) (i : Fin m) :
    ∃ a s' X', Stage P s' X' ∧ s ≤ s' + 1 ∧ ∀ x, X' x → X x ∧ x i = a := by
  cases g with
  | @fixed x y hp =>
    exact ⟨x i, _, _, .fixed hp, by omega, fun w h => ⟨h, congrArg (fun u => u i) h⟩⟩
  | @active U r p =>
    by_cases inside : i ∈ U
    · cases p with
      | last finish =>
        obtain ⟨x, y, h, off⟩ := finish
        refine ⟨x i, _, _, .fixed h, by simp, ?_⟩
        rintro w rfl
        refine ⟨?_, rfl⟩
        intro k hk
        simp at hk
        exact (off k hk.1 hk.2).1
      | @step U r _ nd _ answer cont =>
        refine ⟨answer i, _, _, .active (cont i inside), ?_, ?_⟩
        · rw [List.length_erase_of_mem inside]
          omega
        · intro x h
          constructor
          · intro k hk
            have ne : k ≠ i := fun e => hk (e ▸ inside)
            simpa [answerAt, ne] using h k (fun e => hk (List.mem_of_mem_erase e))
          · simpa [answerAt] using h i nd.not_mem_erase
    · exact ⟨r i, _, _, .active p, by omega, fun x h => ⟨h, h i inside⟩⟩

private theorem stage_bound (tree : Tree m)
    (combine : ∀ x y a b, P x y → Q a b →
      Feasible c R (mix W x a) ∧ Feasible c R (mix W y a) ∧ Feasible c R (mix W x b) ∧
      f (mix W x a) ≠ f (mix W y a) ∧ f (mix W x a) ≠ f (mix W x b))
    (left : Stage P s X) (right : Stage Q t Y)
    (good : ∀ x a, X x → Y a → Feasible c R (mix W x a) → Runs tree d f (mix W x a)) :
    s + t ≤ d := by
  induction tree generalizing X Y s t d with
  | leaf value =>
    obtain ⟨x, y, hp, hx, hy⟩ := left.options
    obtain ⟨a, b, hq, ha, hb⟩ := right.options
    obtain ⟨xa, ya, xb, diffl, diffr⟩ := combine x y a b hp hq
    have base := (good x a hx ha xa).1
    have ls : s = 0 := Nat.eq_zero_of_not_pos fun pos =>
      diffl (base.symm.trans (good y a (hy pos) ha ya).1)
    have rt : t = 0 := Nat.eq_zero_of_not_pos fun pos =>
      diffr (base.symm.trans (good x b hx (hb pos) xb).1)
    omega
  | ask i branch ih =>
    have pos : 1 ≤ d := by
      obtain ⟨x, y, hp, hx, _⟩ := left.options
      obtain ⟨a, b, hq, ha, _⟩ := right.options
      exact (good x a hx ha (combine x y a b hp hq).1).positive
    by_cases inside : i ∈ W
    · obtain ⟨v, t', Y', right', cost, same⟩ := right.reply i
      have bound : s + t' ≤ d - 1 := by
        apply ih v left right'
        intro x a hx ha hv
        obtain ⟨ha', eq⟩ := same a ha
        exact (good x a hx ha' hv).next (by simp [mix, inside, eq])
      omega
    · obtain ⟨v, s', X', left', cost, same⟩ := left.reply i
      have bound : s' + t ≤ d - 1 := by
        apply ih v left' right
        intro x a hx ha hv
        obtain ⟨hx', eq⟩ := same x hx
        exact (good x a hx' ha hv).next (by simp [mix, inside, eq])
      omega

/-- The first outcome of each play is the committed one. The three required
    combinations change either group separately, with no condition on the
    combination that changes both at once. -/
theorem play_product (ok : AdaptiveAtMost c R f d) (left : Plays B z P)
    (right : Plays W z Q) (_sep : ∀ i ∈ B, i ∉ W)
    (combine : ∀ x y a b, P x y → Q a b →
      Feasible c R (mix W x a) ∧ Feasible c R (mix W y a) ∧ Feasible c R (mix W x b) ∧
      f (mix W x a) ≠ f (mix W y a) ∧ f (mix W x a) ≠ f (mix W x b)) :
    B.length + W.length ≤ d + 2 := by
  obtain ⟨tree, solves, depth⟩ := ok
  have bound : B.length - 1 + (W.length - 1) ≤ d := by
    apply stage_bound tree combine (.active left) (.active right)
    intro x a _ _ h
    exact ⟨solves _ h, depth _ h⟩
  omega

#print axioms play_product

end Transfers
