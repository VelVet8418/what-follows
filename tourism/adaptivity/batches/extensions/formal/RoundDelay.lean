import RoundTree
import BatchSharp

/-!
# When every available round matters

If a d-question plan saves one round, it can defer the saving by
asking one question, or use it by asking two together and then proceed
fully sequentially. This criterion includes lists with repeated entries.
-/
namespace Transfers.Rounds
variable {m d e a R : Nat} {P Q : Row m → Prop} {f : Row m → Bool} {c : Row m}

def Need (P : Row m → Prop) (f : Row m → Bool) (d : Nat) :=
  ¬ Can (d-1) P f d

theorem Need.mixed (hard : Need P f d) : ¬Same P f :=
  fun h => hard h.can

theorem Need.sub (hard : Need P f d) (sub : ∀ x, P x → Q x) : Need Q f d :=
  fun run => hard (run.weaken sub (Nat.le_refl _))

theorem Need.of_fail (fail : ¬ Seq P f d) : Need P f d := fun ok => fail ok.seq

theorem Need.one : Need P f 1 ↔ ¬ Same P f := Iff.rfl

theorem criterion : Need P f (d+2) ↔ ¬Same P f ∧
    (∀ i, ∃ v, Need (reply P i v) f (d+1)) ∧
    (∀ i j, ∃ v w, ¬ Seq (reply (reply P i v) j w) f d) := by
  constructor
  · intro hard
    refine ⟨hard.mixed,?_,?_⟩
    · intro i
      apply Classical.byContradiction
      intro none
      apply hard
      refine ⟨[i],by simp,?_⟩
      intro vs
      have ok : Can d (reply P i (vs.headD 0)) f (d+1) := by
        apply Classical.byContradiction
        exact fun h => none ⟨_,h⟩
      refine ok.weaken ?_ (by simp)
      rintro x ⟨hx,h⟩
      exact ⟨hx,by simp [← h]⟩
    intro i j
    apply Classical.byContradiction
    intro none
    apply hard
    refine ⟨[i,j],by simp,?_⟩
    intro vs
    have run : Seq (reply (reply P i (vs.headD 0)) j (vs.tail.headD 0)) f d := by
      apply Classical.byContradiction
      exact fun h => none ⟨_,_,h⟩
    refine run.can.weaken ?_ (by simp)
    rintro x ⟨hx,h⟩
    exact ⟨⟨hx,by simp [← h]⟩,by simp [← h]⟩
  rintro ⟨mix,singles,pairs⟩ win
  obtain ⟨q,nonempty,len,run⟩ := first (a := d) mix win
  cases q with
  | nil => exact nonempty rfl
  | cons i tail =>
    cases tail with
    | nil =>
      obtain ⟨v,hard⟩ := singles i
      apply hard
      exact (run [v]).weaken (fun x hx => ⟨hx.1,by simp [hx.2]⟩) (by simp)
    | cons j rest =>
      obtain ⟨v,w,hard⟩ := pairs i j
      apply hard
      simp only [List.length_cons] at len
      refine Seq.prefix rest (by omega) ?_
      intro vs
      apply (run (v::w::vs)).seq.weaken
      · rintro x ⟨⟨⟨hx,hi⟩,hj⟩,hs⟩
        exact ⟨hx,by simp [hi,hj,hs]⟩
      simp

theorem all_except (pos : 0 < m) : Can 1 (Feasible c R) f (m-1) := by
  let i : Fin m := ⟨0,pos⟩
  apply one.mpr
  exact ⟨_,by rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]; exact Nat.le_refl _,
    BatchSharp.fixed_all_except c R f i⟩

/-- Requiring all d rounds to attain depth d costs at least d+2 columns. -/
theorem dimension (large : 2 ≤ d) (hard : Need (Feasible c R) f d) : d+2 ≤ m := by
  by_cases pos : 0 < m
  · apply Nat.le_of_not_gt
    intro small
    apply hard
    exact ((all_except pos).more (show 1 ≤ d-1 by omega)).weaken (fun _ hx => hx) (by omega)
  apply False.elim
  apply hard.mixed
  intro x y _ _
  have eq : x = y := by funext i; have := i.isLt; omega
  rw [eq]

def Stair (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat) :=
  AdaptiveMinimum c R f d ∧ (∀ a, 0 < a → a < d → MinimumCost c R f a (d+1)) ∧
    ∀ a, d ≤ a → MinimumCost c R f a d

theorem sharp (size : m = d+2) (hard : Need (Feasible c R) f d)
    (ok : Seq (Feasible c R) f d) : Stair c R f d := by
  have low (e) (win : Seq (Feasible c R) f e) : d ≤ e := by
    apply Nat.le_of_not_gt
    intro short
    exact hard ((win.can.more (show e ≤ d-1 by omega)).weaken (fun _ hx => hx) (by omega))
  refine ⟨⟨adaptive.mp ok.can,?_⟩,?_,?_⟩
  · intro e run
    exact low e (Can.seq (adaptive.mpr run))
  · intro a pos small
    refine ⟨?_,?_⟩
    · exact ((all_except (show 0 < m by omega)).more pos).weaken (fun _ hx => hx) (by omega)
    intro e win
    apply Nat.le_of_not_gt
    intro short
    exact hard ((Can.more win (show a ≤ d-1 by omega)).weaken (fun _ hx => hx) (by omega))
  intro a le
  exact ⟨ok.can.more le,fun e win => low e (Can.seq win)⟩

#print axioms criterion
#print axioms dimension
#print axioms sharp
end Transfers.Rounds
