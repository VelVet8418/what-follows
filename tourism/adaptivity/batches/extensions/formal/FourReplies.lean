import FourGrowth
import EightReplies

/-!
# Twelve passing rows defeat every pair of lists costing five

For i in B,C,D take either its capacity minus one with a two on E or F,
or its full capacity with a one on G or H. The answer on A is the same
in all four cases at i. Each admissible transfer is tested on the base
instance. The growth at i stays with the first
row, all other first-row growth goes to A. Equal replies remain equal.
A failed row cannot begin passing under this extension.
-/
namespace Transfers.Four

open Eight (Block Cell choose chosen outside altered)

def pick (x : Row 8) : Cell := if x 1 > 0 then 1 else if x 2 > 0 then 2 else 3

def grow (p : Rise) (t : Nat) (x : Row 8) := lift p t (pick x) x

def sample : List (Row 8) :=
  [row 8 7 0 0 2 0 0 0, row 8 7 0 0 0 2 0 0, row 8 8 0 0 0 0 1 0, row 8 8 0 0 0 0 0 1,
   row 10 0 5 0 2 0 0 0, row 10 0 5 0 0 2 0 0, row 10 0 6 0 0 0 1 0, row 10 0 6 0 0 0 0 1,
   row 12 0 0 3 2 0 0 0, row 12 0 0 3 0 2 0 0, row 12 0 0 4 0 0 1 0, row 12 0 0 4 0 0 0 1]

theorem checked : ∀ x ∈ sample,
    (∀ i ∈ List.finRange 8, x i ≤ cap zero 0 0 i) ∧ total x = 17 ∧
      ∃ w ∈ large, ∃ b ∈ ([4,5,6,7] : Block),
        w.1 = [pick x,b] ∧ w.2 ≤ rest x ∧ rest x ≤ (w.1.map x).sum := by
  decide +kernel

theorem small {x : Row 8} (mem : x ∈ sample) : OK zero 0 0 x :=
  ⟨fun i => (checked x mem).1 i (List.mem_finRange _),(checked x mem).2.1⟩

private theorem agrees : ∀ x ∈ sample, ∀ y ∈ sample, ∀ i ∈ List.finRange 8,
    x i = y i → (i = 0 → pick x = pick y) ∧ (i = pick x ↔ i = pick y) := by
  decide +kernel

private theorem grow_agree {x y : Row 8} {Q : Block} (p : Rise) (t : Nat)
    (hx : x ∈ sample) (hy : y ∈ sample)
    (same : Agree Q x y) : Agree Q (grow p t x) (grow p t y) := by
  intro i hi
  have eq := same i hi
  obtain ⟨lead,medium⟩ := agrees x hx y hy i (List.mem_finRange _) eq
  by_cases zero : i = 0
  · simp only [grow,lift,add,eq,lead zero]
  by_cases yes : i = pick x
  · have have_eq := yes.symm.trans (medium.mp yes)
    simp only [grow,lift,add,eq,have_eq]
  simp [grow,lift,add,gain,zero,yes,mt medium.mpr yes,eq]

theorem accepted {x : Row 8} (p : Rise) (t z : Nat) (mem : x ∈ sample) :
    OK p t z (grow p t x) ∧ result p t z (grow p t x) = true := by
  have ok : OK p t z (grow p t x) := by
    simpa only [Nat.zero_add,grow] using lift_ok p t z (pick x) (small mem)
  refine ⟨ok,(classify ok).mpr (.inr (.inr ?_))⟩
  obtain ⟨w,hw,b,hb,eq,low,hi⟩ := (checked x mem).2.2
  have zero : pick x ≠ 0 := by unfold pick; split <;> first | decide | split <;> decide
  have tiny : delta p b = 0 := by
    simp at hb
    rcases hb with r|r|r|r <;> subst b <;> rfl
  have rise : rest (grow p t x) = rest x + delta p (pick x) := by
    have mass := (facts ok).all
    have orig : x 0 + rest x = 17 := (facts (small mem)).all
    have le : delta p (pick x) ≤ p.sum := by
      rw [← delta_sum p]
      exact Batch.cell_le_mass _ (List.mem_finRange _)
    have val : grow p t x 0 = x 0 + (p.sum+t-delta p (pick x)) := rfl
    omega
  have inc : (w.1.map (delta p)).sum = delta p (pick x) := by simp [eq,tiny]
  have more : (w.1.map x).sum + delta p (pick x) ≤ (w.1.map (grow p t x)).sum := by
    rw [eq]
    simp only [grow,lift,add,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    have addi : gain p t (pick x) (pick x) = delta p (pick x) := by simp [gain,zero]
    omega
  exact ⟨w,hw,by omega,by omega⟩

private def change (x : Row 8) (H : Block) : Bool :=
  H.any fun i => decide (0 < x i) && H.any fun j =>
    decide (i ≠ j ∧ x j < cap zero 0 0 j) && !test zero 0 0 (altered x i j)

private def defeats (first : Block) (pivot : Row 8) : Bool :=
  let fiber := sample.filter fun x => decide (first.map x = first.map pivot)
  (choose 3 (outside first)).all fun H => fiber.any fun x => change x H

set_option maxHeartbeats 10000000 in
private theorem coverage : ∀ k ∈ List.range 6, ∀ U ∈ choose k (List.finRange 8),
    sample.any (defeats U) = true := by
  decide +kernel

private theorem hidden {q s U : Block}
    (same : ∀ i, i ∈ U ↔ i ∈ q) (budget : q.length + s.length ≤ 5) :
    ∃ H ∈ choose 3 (outside U), ∀ i ∈ H, i ∉ q ∧ i ∉ s := by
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
  have size : (V.take 3).length = 3 := by rw [List.length_take]; omega
  have part : (V.take 3).Sublist V := List.take_sublist _ _
  have smaller : V.Sublist (outside U) := List.filter_sublist
  have pick := chosen (part.trans smaller)
  rw [size] at pick
  exact ⟨_,pick,fun i h => (mem i).mp (part.subset h)⟩

private theorem opposite {q s H : Block} {x : Row 8} (ok : OK zero 0 0 x)
    (free : ∀ i ∈ H, i ∉ q ∧ i ∉ s) (flip : change x H = true) :
    ∃ y, OK zero 0 0 y ∧ Agree q x y ∧ Agree s x y ∧ test zero 0 0 y = false := by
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
      have := tr.gain
      simp [altered,a]
      omega
    simpa [altered,a,b] using (tr.off k a b).symm
  exact ⟨y,hy,Batch.transfer_agree tr (free i hi).1 (free j hj).1,
    Batch.transfer_agree tr (free i hi).2 (free j hj).2,by rw [eq]; exact no⟩

theorem batch_lower {p : Rise} {t z d : Nat}
    (ok : TwoBatchAtMost (cap p t z) (17+p.sum+t) (result p t z) d) : 6 ≤ d := by
  apply Classical.byContradiction
  intro tooSmall
  obtain ⟨q,next⟩ := two_batch_iff.mp ok
  obtain ⟨x,hx⟩ : ∃ x, x ∈ sample := ⟨_,List.mem_cons_self⟩
  obtain ⟨s₀,budget,_⟩ := next (grow p t x) (accepted p t z hx).1
  let U := (List.finRange 8).filter fun i => decide (i ∈ q)
  have same (i) : i ∈ U ↔ i ∈ q := by simp [U]
  have sub : U.Sublist (List.finRange 8) := List.filter_sublist
  have le := (sub.nodup (List.nodup_finRange _)).length_le_of_subset
    (show U ⊆ q from fun i h => (same i).mp h)
  have win := coverage U.length (List.mem_range.mpr (by omega)) U (chosen sub)
  obtain ⟨pivot,hp,bad⟩ := List.any_eq_true.mp win
  obtain ⟨s,cost,correct⟩ := next (grow p t pivot) (accepted p t z hp).1
  obtain ⟨H,hH,free⟩ := hidden (s := s) same (by omega)
  obtain ⟨a,ha,flip⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad H hH)
  obtain ⟨mem,reply⟩ := List.mem_filter.mp ha
  have agree : Agree q a pivot :=
    fun i h => answers_eq_iff.mp (of_decide_eq_true reply) i ((same i).mpr h)
  obtain ⟨feasible,yes⟩ := accepted p t z mem
  obtain ⟨b,hb,aq,asame,no⟩ := opposite (small mem) free flip
  have valid : OK p t z (lift p t (pick a) b) := by
    simpa only [Nat.zero_add] using lift_ok p t z (pick a) hb
  have neg : result p t z (lift p t (pick a) b) = false := by
    simpa only [Nat.zero_add] using fail p t z (pick a) hb no
  have replyQ := grow_agree p t mem hp agree
  have matchQ : Agree q (lift p t (pick a) b) (grow p t pivot) := by
    intro i hi
    exact (lift_agree p t (pick a) aq i hi).symm.trans (replyQ i hi)
  have eq := correct _ _ feasible valid replyQ matchQ (lift_agree p t (pick a) asame)
  rw [yes,neg] at eq
  contradiction

#print axioms batch_lower

end Transfers.Four
