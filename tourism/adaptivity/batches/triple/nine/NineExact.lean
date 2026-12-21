import NineReplies
import GapSharp

/-!
# Nine columns suffice for the full two-query loss

Use the checked replies for sets to defeat arbitrary lists, including
lists that repeat a column. The common rank-three upper bound then
transfers the two-batch lower bound to sequential depth.
-/
namespace Transfers.Nine

private theorem hidden {q s U : Block}
    (same : ∀ i, i ∈ U ↔ i ∈ q) (budget : q.length + s.length ≤ 6) :
    ∃ H ∈ choose 3 (outside U), ∀ i ∈ H, i ∉ q ∧ i ∉ s := by
  let V := (outside U).filter fun i => decide (i ∉ s)
  have mem (i) : i ∈ V ↔ i ∉ q ∧ i ∉ s := by simp [V,outside,same,and_comm]
  have sub : List.finRange 9 ⊆ q ++ s ++ V := by
    intro i _
    simp only [List.mem_append,mem]
    by_cases h : i ∈ q
    · exact Or.inl (Or.inl h)
    by_cases k : i ∈ s
    · exact Or.inl (Or.inr k)
    exact Or.inr ⟨h,k⟩
  have le := (List.nodup_finRange _).length_le_of_subset sub
  rw [List.length_finRange,List.length_append,List.length_append] at le
  have size : (V.take 3).length = 3 := by rw [List.length_take]; omega
  have part : (V.take 3).Sublist V := List.take_sublist _ _
  have smaller : V.Sublist (outside U) := List.filter_sublist
  have pick := chosen (part.trans smaller)
  rw [size] at pick
  exact ⟨_,pick,fun i h => (mem i).mp (part.subset h)⟩

private theorem opposite {q s H : Block} {x : Row 9} (ok : OK x)
    (free : ∀ i ∈ H, i ∉ q ∧ i ∉ s) (flip : change x H = true) :
    ∃ y, OK y ∧ Agree q x y ∧ Agree s x y ∧ result y = false := by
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

theorem batch_lower {d : Nat} (ok : TwoBatchAtMost cap 11 result d) : 7 ≤ d := by
  apply Classical.byContradiction
  intro tooSmall
  obtain ⟨q,next⟩ := two_batch_iff.mp ok
  obtain ⟨x,hx⟩ : ∃ x, x ∈ sample := ⟨_,List.mem_cons_self⟩
  obtain ⟨s₀,budget,_⟩ := next x (accepted hx).1
  let U := (List.finRange 9).filter fun i => decide (i ∈ q)
  have same (i) : i ∈ U ↔ i ∈ q := by simp [U]
  have sub : U.Sublist (List.finRange 9) := List.filter_sublist
  have le := (sub.nodup (List.nodup_finRange _)).length_le_of_subset
    (show U ⊆ q from fun i h => (same i).mp h)
  have win := coverage U.length (List.mem_range.mpr (by omega)) U (chosen sub)
  obtain ⟨pivot,hp,bad⟩ := List.any_eq_true.mp win
  obtain ⟨s,cost,correct⟩ := next pivot (accepted hp).1
  obtain ⟨H,hH,free⟩ := hidden (s := s) same (by omega)
  obtain ⟨a,ha,flip⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad H hH)
  obtain ⟨mem,reply⟩ := List.mem_filter.mp ha
  have agree : Agree q a pivot :=
    fun i h => answers_eq_iff.mp (of_decide_eq_true reply) i ((same i).mpr h)
  obtain ⟨feasible,yes⟩ := accepted mem
  obtain ⟨b,hb,aq,asame,no⟩ := opposite feasible free flip
  have eq := correct a b feasible hb agree
    (fun i h => (aq i h).symm.trans (agree i h)) asame
  rw [yes,no] at eq
  contradiction

theorem positive_capacity : ∀ i, 0 < cap i := by decide

theorem nine_columns : Gap.Exact cap 11 result (List.finRange 9) 5 7 := by
  have lower (q : Block) (ok : Sufficient cap 11 result q) : 7 ≤ q.length :=
    batch_lower (two_batch_of_sufficient ok)
  refine ⟨⟨adaptive,?_⟩,⟨two_batch_of_sufficient fixed,fun _ h => batch_lower h⟩,
    ⟨lower,_,fixed,rfl⟩,?_,?_⟩
  · intro d h
    have := batch_lower (three_peak_from_adaptive (R := 11) (u := 10) (v := 11)
      positive_capacity h)
    omega
  · exact fixed
  · intro n h
    have le := lower _ h
    rw [List.length_take] at le
    omega

theorem sharp_from_nine {m : Nat} (enough : 9 ≤ m) :
    Gap.Upper m 3 2 ∧ ∀ gap, Gap.Upper m 3 gap → 2 ≤ gap := by
  by_cases h : m = 9
  · subst m
    constructor
    · intro c R D B u v pos seq batch
      exact (three_peak_two_batch_gap pos seq batch).2
    · intro gap upper
      have := upper cap 11 5 7 10 11 positive_capacity nine_columns.1 nine_columns.2.1
      omega
  exact Gap.sharp_three (by omega)

#print axioms batch_lower
#print axioms nine_columns
#print axioms sharp_from_nine

end Transfers.Nine
