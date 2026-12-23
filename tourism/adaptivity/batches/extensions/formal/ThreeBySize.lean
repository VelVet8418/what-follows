import RoundSharp
import SixGap
import EightExact

/-!
# Sharp two-list allowances by dimension at common rank three

At up to four positions two lists always suffice at no extra cost.
At five and six the sharp allowance is one. At eight or more it is two.
At seven a loss of one occurs, and the only possible depths for a larger
loss are three and four.
-/
namespace Transfers.Rounds
variable {m d a : Nat}

theorem Attains.lower (example' : Attains m d) (upper : Gap.Upper m 3 a) :
    1 ≤ a := by
  obtain ⟨g,pos,_,_,_,exact'⟩ := example'
  have ex := exact' _ (List.Perm.refl _)
  unfold Game.f at ex
  have := upper g.c g.R d (d+1) ((g.u : Int)-1) ((g.v : Int)-1) pos ex.1 ex.2.1
  omega

theorem at_least_one (size : 5 ≤ m) (upper : Gap.Upper m 3 a) : 1 ≤ a := by
  by_cases large : 8 ≤ m
  · have := (Eight.sharp_from_eight large).2 _ upper
    omega
  have h := (minimum_dimension (d := m-2) (by omega) (by omega)).1
  rw [Nat.sub_add_cancel (show 2 ≤ m by omega)] at h
  exact h.lower upper

theorem small_upper (size : m ≤ 6) : Gap.Upper m 3 1 := by
  intro c R D B u v _ ha hb
  by_cases six : m = 6
  · exact (Six.gap six ha hb).2
  by_cases short : D ≤ 2
  · exact Nat.le_trans (hb.2 D (depth_two ha.1 short)) (Nat.le_succ _)
  by_cases pos : 0 < m
  · have b := two.mp ((all_except (c := c) (R := R) (f := voteN c 3 3 u v) pos).extra)
    have := hb.2 _ b
    omega
  have := two_batches_small (by omega) ha hb
  omega

/-- Exact uniform loss outside the one remaining dimension. -/
theorem allowance (other : m ≠ 7) :
    Gap.Upper m 3 a ↔ m ≤ 4 ∨ (m ≤ 6 ∧ 1 ≤ a) ∨ 2 ≤ a := by
  constructor
  · intro upper
    by_cases few : m ≤ 4
    · exact .inl few
    by_cases middle : m ≤ 6
    · exact .inr (.inl ⟨middle,at_least_one (by omega) upper⟩)
    exact .inr (.inr ((Eight.sharp_from_eight (by omega)).2 a upper))
  intro allowed c R D B u v pos ha hb
  rcases allowed with few|⟨middle,one⟩|two
  · have := two_batches_small few ha hb
    omega
  · have := small_upper middle c R D B u v pos ha hb
    omega
  have := (three_peak_two_batch_gap pos ha hb).2
  omega

theorem seven_depth {c : Row 7} {R D B : Nat} {u v : Int}
    (ha : AdaptiveMinimum c R (voteN c 3 3 u v) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 u v) B) (loss : D+2 ≤ B) :
    D = 3 ∨ D = 4 := by
  by_cases short : D ≤ 2
  · have := hb.2 _ (depth_two ha.1 short)
    omega
  have bound := hb.2 _ (two_batch_of_sufficient
    (BatchSharp.fixed_all_except c R (voteN c 3 3 u v) 0))
  rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange] at bound
  omega

#print axioms at_least_one
#print axioms allowance
#print axioms seven_depth
end Transfers.Rounds
