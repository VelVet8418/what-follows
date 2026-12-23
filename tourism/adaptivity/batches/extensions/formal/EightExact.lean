import EightLift
import NineExact

/-!
# Eight columns suffice for the full two-query loss

Use the checked replies for sets to defeat arbitrary lists, including
lists that repeat a column. The common rank-three upper bound then
transfers the two-batch lower bound to sequential depth.
-/
namespace Transfers.Eight

private theorem hidden {q s U : Block}
    (same : ∀ i, i ∈ U ↔ i ∈ q) (budget : q.length + s.length ≤ 6) :
    ∃ H ∈ choose 2 (outside U), ∀ i ∈ H, i ∉ q ∧ i ∉ s := by
  let V := (outside U).filter fun i => decide (i ∉ s)
  have mem (i) : i ∈ V ↔ i ∉ q ∧ i ∉ s := by simp [V,outside,same,and_comm]
  have sub : List.finRange 8 ⊆ q ++ s ++ V := by
    intro i _
    simp only [List.mem_append,mem]
    by_cases h : i ∈ q
    · exact Or.inl (Or.inl h)
    by_cases k : i ∈ s
    · exact Or.inl (Or.inr k)
    exact Or.inr ⟨h,k⟩
  have le := (List.nodup_finRange _).length_le_of_subset sub
  rw [List.length_finRange,List.length_append,List.length_append] at le
  have size : (V.take 2).length = 2 := by rw [List.length_take]; omega
  have part : (V.take 2).Sublist V := List.take_sublist _ _
  have smaller : V.Sublist (outside U) := List.filter_sublist
  have pick := chosen (part.trans smaller)
  rw [size] at pick
  exact ⟨_,pick,fun i h => (mem i).mp (part.subset h)⟩

private theorem opposite {q s H : Block} {x : Row 8} (ok : OK 0 0 x)
    (free : ∀ i ∈ H, i ∉ q ∧ i ∉ s) (flip : change x H = true) :
    ∃ y, OK 0 0 y ∧ Agree q x y ∧ Agree s x y ∧ result 0 0 y = false := by
  simp only [change,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at flip
  obtain ⟨i,hi,pos,j,hj,⟨ij,room⟩,no⟩ := flip
  obtain ⟨y,hy,tr⟩ := Batch.move_unit ok ij pos room
  have eq : y = altered x i j := by
    funext k
    by_cases a : k = i
    · subst k
      have := tr.loss
      simp [altered]
      omega
    by_cases b : k = j
    · subst k
      simpa [altered,a] using tr.gain
    simpa [altered,a,b] using (tr.off k a b).symm
  exact ⟨y,hy,Batch.transfer_agree tr (free i hi).1 (free j hj).1,
    Batch.transfer_agree tr (free i hi).2 (free j hj).2,
    (result_eq hy).trans (by rw [eq]; exact no)⟩

theorem batch_lower {t z d : Nat} (ok : TwoBatchAtMost (cap t z) (13+2*t+z) (result t z) d) : 7 ≤ d := by
  apply Classical.byContradiction
  intro tooSmall
  obtain ⟨q,next⟩ := two_batch_iff.mp ok
  obtain ⟨x,hx⟩ : ∃ x, x ∈ sample := ⟨_,List.mem_cons_self⟩
  obtain ⟨s₀,budget,_⟩ := next (lift t z x) (accepted t z hx).1
  let U := (List.finRange 8).filter fun i => decide (i ∈ q)
  have same (i) : i ∈ U ↔ i ∈ q := by simp [U]
  have sub : U.Sublist (List.finRange 8) := List.filter_sublist
  have le := (sub.nodup (List.nodup_finRange _)).length_le_of_subset
    (show U ⊆ q from fun i h => (same i).mp h)
  have win := coverage U.length (List.mem_range.mpr (by omega)) U (chosen sub)
  obtain ⟨pivot,hp,bad⟩ := List.any_eq_true.mp win
  obtain ⟨s,cost,correct⟩ := next (lift t z pivot) (accepted t z hp).1
  obtain ⟨H,hH,free⟩ := hidden (s := s) same (by omega)
  obtain ⟨a,ha,flip⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad H hH)
  obtain ⟨mem,reply⟩ := List.mem_filter.mp ha
  have agree : Agree q a pivot :=
    fun i h => answers_eq_iff.mp (of_decide_eq_true reply) i ((same i).mpr h)
  obtain ⟨feasible,yes⟩ := accepted t z mem
  obtain ⟨b,hb,aq,asame,no⟩ := opposite (small mem) free flip
  obtain ⟨valid,fail⟩ := failed t z mem hb no
  have replyQ := lift_agree t z agree
  have agreeQ : Agree q (lift t z a) (stretch t z b (gain a) (bonus a)) := by
    intro i hi
    simp only [lift,stretch,aq i hi]
  have agreeS : Agree s (lift t z a) (stretch t z b (gain a) (bonus a)) := by
    intro i hi
    simp only [lift,stretch,asame i hi]
  have eq := correct _ _ feasible valid replyQ
    (fun i h => (agreeQ i h).symm.trans (replyQ i h)) agreeS
  rw [yes,fail] at eq
  contradiction

theorem positive_capacity (t z : Nat) : ∀ i, 0 < cap t z i := by
  have pos : ∀ i, 0 < base i := by decide
  intro i
  have := pos i
  unfold cap stretch
  omega

/-- The same four costs for every pair of parameters, with unbounded capacities. -/
theorem family (t z : Nat) :
    Gap.Exact (cap t z) (13+2*t+z) (result t z) (List.finRange 8) 5 7 := by
  have lower (q : Block) (ok : Sufficient (cap t z) (13+2*t+z) (result t z) q) : 7 ≤ q.length :=
    batch_lower (two_batch_of_sufficient ok)
  refine ⟨⟨adaptive t z,?_⟩,⟨two_batch_of_sufficient (fixed t z),fun _ h => batch_lower h⟩,
    ⟨lower,_,fixed t z,rfl⟩,?_,?_⟩
  · intro d h
    have := batch_lower (t := t) (z := z) (three_peak_from_adaptive (R := 13+2*t+z)
      (u := 12+2*(t : Int)+z) (v := 18+3*(t : Int)+2*z) (positive_capacity t z) h)
    omega
  · exact fixed t z
  · intro n h
    have le := lower _ h
    rw [List.length_take] at le
    omega

theorem eight_columns : Gap.Exact base 13 (voteN base 3 3 12 18) (List.finRange 8) 5 7 := by
  have zero : cap 0 0 = base := by funext i; simp [cap,stretch]
  simpa [result,zero] using family 0 0

theorem sharp_from_eight {m : Nat} (enough : 8 ≤ m) :
    Gap.Upper m 3 2 ∧ ∀ gap, Gap.Upper m 3 gap → 2 ≤ gap := by
  by_cases h : m = 8
  · subst m
    constructor
    · intro c R D B u v pos seq batch
      exact (three_peak_two_batch_gap pos seq batch).2
    · intro gap upper
      have pos : ∀ i, 0 < base i := by decide
      have := upper base 13 5 7 12 18 pos eight_columns.1 eight_columns.2.1
      omega
  exact Nine.sharp_from_nine (by omega)

#print axioms batch_lower
#print axioms family
#print axioms eight_columns
#print axioms sharp_from_eight

end Transfers.Eight
