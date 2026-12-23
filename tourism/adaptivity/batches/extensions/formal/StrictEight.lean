import StrictEightPlan
import RoundEvidence
import EightExact
import CompactFour

/-!
# A two-question penalty with slack in both rows

A reply to the first batch is represented by a passing completion.
For every possible unread pair, some passing completion in that reply
class can be changed on just that pair to a failing one. These checks
place no sparsity restriction on either row.
-/
namespace Transfers.Rounds.StrictEight

open Eight (Block choose chosen outside altered)

def unpack (n : Nat) : Row 8 := digit n

def flip (x : Row 8) (H : Block) : Bool :=
  H.any fun i => H.any fun j => game.endTest 0 (altered x i j) false

def refuses (Q : Block) (z : Nat) : Bool :=
  let fiber := replies.filter fun a => decide (Q.map (unpack a) = Q.map (unpack z))
  (choose 2 (outside Q)).all fun H => fiber.any fun a => flip (unpack a) H

private theorem accepted {a : Nat} (mem : a ∈ replies) :
    Feasible game.c game.R (unpack a) ∧ game.f (unpack a) = true := by
  have h : ∀ w ∈ replies, game.endTest 0 (unpack w) true = true := by decide +kernel
  have ok := Game.endTest_ok (by decide) (h a mem)
  exact ⟨ok.1.1,ok.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
theorem covers : ∀ k ∈ List.range 7, ∀ Q ∈ choose k (List.finRange 8),
    replies.any (refuses Q) = true := by decide +kernel

/-- A budget of six leaves two distinct positions, even with repeats. -/
private theorem unread {q s U : Block}
    (same : ∀ i, i ∈ U ↔ i ∈ q) (budget : q.length+s.length ≤ 6) :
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
  have more : V.Sublist (outside U) := List.filter_sublist
  have pick := chosen (part.trans more)
  rw [size] at pick
  exact ⟨_,pick,fun i h => (mem i).mp (part.subset h)⟩

theorem batch_lower {d : Nat} (ok : TwoBatchAtMost game.c game.R game.f d) : 7 ≤ d := by
  apply Classical.byContradiction
  intro small
  obtain ⟨q,next⟩ := two_batch_iff.mp ok
  obtain ⟨z,hz⟩ : ∃ z, z ∈ replies := ⟨_,List.mem_cons_self⟩
  obtain ⟨s₀,budget,_⟩ := next _ (accepted hz).1
  let U := (List.finRange 8).filter fun i => decide (i ∈ q)
  have same (i) : i ∈ U ↔ i ∈ q := by simp [U]
  have sub : U.Sublist (List.finRange 8) := List.filter_sublist
  have le := (sub.nodup (List.nodup_finRange _)).length_le_of_subset
    (show U ⊆ q from fun i h => (same i).mp h)
  have win := covers U.length (List.mem_range.mpr (by omega)) U (chosen sub)
  obtain ⟨p,hp,bad⟩ := List.any_eq_true.mp win
  obtain ⟨s,cost,correct⟩ := next _ (accepted hp).1
  obtain ⟨H,hH,free⟩ := unread (s := s) same (by omega)
  obtain ⟨a,ha,change⟩ := List.any_eq_true.mp (List.all_eq_true.mp bad H hH)
  obtain ⟨mem,reply⟩ := List.mem_filter.mp ha
  have agree : Agree q (unpack a) (unpack p) :=
    fun i h => answers_eq_iff.mp (of_decide_eq_true reply) i ((same i).mpr h)
  obtain ⟨first,yes⟩ := accepted mem
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp change
  obtain ⟨j,hj,fail⟩ := List.any_eq_true.mp h
  have second := Game.endTest_ok (by decide) fail
  have off (k : Fin 8) (ki : k ≠ i) (kj : k ≠ j) :
      altered (unpack a) i j k = unpack a k := by simp [altered,ki,kj]
  have other : Agree q (altered (unpack a) i j) (unpack p) := by
    intro k hk
    rw [off k (fun e => (free i hi).1 (e ▸ hk)) (fun e => (free j hj).1 (e ▸ hk))]
    exact agree k hk
  have last : Agree s (unpack a) (altered (unpack a) i j) := by
    intro k hk
    exact (off k (fun e => (free i hi).2 (e ▸ hk)) (fun e => (free j hj).2 (e ▸ hk))).symm
  have eq := correct _ _ first second.1.1 agree other last
  rw [yes,second.2] at eq
  contradiction

theorem exact_costs : Gap.Exact game.c game.R game.f (List.finRange 8) 5 7 := by
  have fixed : Sufficient game.c game.R game.f ((List.finRange 8).take 7) :=
    prefix_all_but_one (.refl _)
  have lower (q : Block) (ok : Sufficient game.c game.R game.f q) : 7 ≤ q.length :=
    batch_lower (two_batch_of_sufficient ok)
  refine ⟨⟨Rounds.adaptive.mp upper.can,?_⟩,
    ⟨two_batch_of_sufficient fixed,fun _ h => batch_lower h⟩,
    ⟨lower,_,fixed,rfl⟩,fixed,?_⟩
  · intro d h
    have pos : ∀ i, 0 < game.c i := by decide
    have bound := batch_lower (three_peak_from_adaptive (R := game.R)
      (u := (game.u : Int)-1) (v := (game.v : Int)-1) pos h)
    omega
  · intro n h
    have le := lower _ h
    rw [List.length_take] at le
    omega

#print axioms covers
#print axioms batch_lower
#print axioms exact_costs
end Transfers.Rounds.StrictEight
