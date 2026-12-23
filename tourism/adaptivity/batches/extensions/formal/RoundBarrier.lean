import RoundDelay

/-!
# Local lower bounds, including previously read positions

In a first list only new positions can help. A position with a reply
already defeating a fully sequential continuation also rules out every
initial pair containing it. This leaves pair tests only between distinct
positions for which the single-query argument uses a round constraint.
-/
namespace Transfers.Rounds
variable {m d : Nat} {P Q : Row m → Prop} {f : Row m → Bool}
    {free : Fin m → Prop} {i j : Fin m}

def Pinned (P : Row m → Prop) (i : Fin m) := ∃ v, ∀ x, P x → x i = v

def Bars (P : Row m → Prop) (f : Row m → Bool) (d : Nat) (i : Fin m) :=
  ∃ v, ¬ Seq (reply P i v) f d

def Blocks (P : Row m → Prop) (f : Row m → Bool) (d : Nat) (i j : Fin m) :=
  ∃ v w, ¬ Seq (reply (reply P i v) j w) f d

theorem Need.short (hard : Need P f (d+1)) : ¬ Seq P f d := by
  intro win
  exact hard (win.can.weaken (fun _ h => h) (Nat.le_succ _))

theorem Bars.mixed (h : Bars P f d i) : ¬ Same P f := by
  obtain ⟨_,bad⟩ := h
  exact fun same => bad (same.seq.weaken (fun _ hx => hx.1) (Nat.le_refl _))

theorem Bars.pair (h : Bars P f (d+1) i) (j : Fin m) : Blocks P f d i j := by
  obtain ⟨v,bad⟩ := h
  apply Classical.byContradiction
  intro none
  apply bad
  exact Seq.ask j (fun w => Classical.byContradiction fun fail => none ⟨v,w,fail⟩)

theorem Blocks.symm (h : Blocks P f d i j) : Blocks P f d j i := by
  obtain ⟨v,w,bad⟩ := h
  exact ⟨w,v,fun ok => bad (ok.weaken
    (fun x hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩) (Nat.le_refl _))⟩

theorem bars_all (some : ∃ i, free i)
    (fixed : ∀ i, ¬free i → Pinned P i)
    (hit : ∀ i, free i → Bars P f d i) : ¬Seq P f (d+1) := by
  obtain ⟨k,hk⟩ := some
  obtain ⟨v,hard⟩ := hit k hk
  intro run
  obtain ⟨i,next⟩ := split_single run (hit k hk).mixed
  by_cases unknown : free i
  · obtain ⟨w,bad⟩ := hit i unknown
    exact bad (next w)
  obtain ⟨w,same⟩ := fixed i unknown
  exact hard ((next w).weaken (fun x hx => ⟨hx.1,same x hx.1⟩) (Nat.le_refl _))

theorem need_all (some : ∃ i, free i)
    (fixed : ∀ i, ¬free i → Pinned P i)
    (hit : ∀ i, free i → ∃ v, Need (reply P i v) f (d+1))
    (together : ∀ i j, free i → free j → i ≠ j → Blocks P f d i j) :
    Need P f (d+2) := by
  have light (i) (hi : free i) : Bars P f d i := by
    obtain ⟨v,h⟩ := hit i hi
    exact ⟨v,h.short⟩
  have short := bars_all some fixed light
  have known (i) (hi : ¬free i) : Bars P f (d+1) i := by
    obtain ⟨v,same⟩ := fixed i hi
    exact ⟨v,fun win => short (win.weaken (fun x hx => ⟨hx,same x hx⟩) (Nat.le_refl _))⟩
  refine criterion.mpr ⟨fun h => short h.seq,?_,?_⟩
  · intro i
    by_cases hi : free i
    · exact hit i hi
    obtain ⟨v,bad⟩ := known i hi
    exact ⟨v,Need.of_fail bad⟩
  intro i j
  by_cases hi : free i
  · by_cases hj : free j
    · by_cases eq : i = j
      · subst j
        obtain ⟨v,bad⟩ := light i hi
        exact ⟨v,v,fun win => bad (win.weaken (fun _ hx => ⟨hx,hx.2⟩) (Nat.le_refl _))⟩
      exact together i j hi hj eq
    exact ((known j hj).pair i).symm
  exact (known i hi).pair j

#print axioms bars_all
#print axioms need_all
end Transfers.Rounds
