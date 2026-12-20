import SoloFork
import Schedule

/-!
# Schedules when the other row already passes

If the donor is asked, a positive last value can take its place. When
that value is zero, reduce the answer at the donor by one and reserve
the extra unit for the two unasked columns.
-/

namespace Transfers.Solo

variable {m : Nat} {c z : Row m} {R d last : Nat} {u v : Int}
variable {i j a p q : Fin m} {B E : List (Fin m)} {L : List Nat} {bonus : Bool}

theorem plan_bound (ok : AdaptiveAtMost c R (vote c u v) d)
    (jump : Jump c R u E z i j a) (otherPass : Other c z v i p q)
    (plan : Plan c z i j a p q B L last bonus) :
    B.length + bonus.toNat ≤ d := by
  let reply := if last = 0 then z j - 1 else z j
  let donor := if last = 0 then 1 else last
  have small := jump.small j jump.ij.symm jump.aj.symm
  have pos := jump.pos
  apply schedule_marked (z := z) (a := last) (reply := reply) ok plan.nd plan.mj plan.len
  · intro g U perm r vals off
    have places := (List.Perm.swap j g U).trans (perm.cons j)
    have values : (U.map r).Perm (last :: L) := vals.trans List.perm_append_comm
    have hg := perm.mem_iff.mp List.mem_cons_self
    exact finish jump otherPass plan places values
      (fun k hk => off k (fun h => hk (List.mem_cons_of_mem _ h)))
      (Nat.le_of_eq (off j plan.mj)) hg (fun _ => Nat.le_refl _) pos small plan.bound rfl
  · intro g h U perm r vals rj off
    have places : (g :: h :: j :: U).Perm (j :: B) :=
      ((List.Perm.swap j h U).cons g).trans
        ((List.Perm.swap j g (h :: U)).trans (perm.cons j))
    have values : ((j :: U).map r).Perm (reply :: L) := by
      rw [List.map_cons, rj]
      exact vals.cons _
    have hg := perm.mem_iff.mp List.mem_cons_self
    have hh := perm.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)
    have hj : h = j → donor ≤ z j := fun eq => False.elim (plan.mj (eq ▸ hh))
    have := plan.bound
    have facts : r j ≤ z j ∧ 0 < donor ∧ donor ≤ min (z i) (z a) ∧
        reply ≤ min (z i) (z a) ∧ donor + reply = z j + last := by
      rw [rj]
      by_cases zero : last = 0 <;> simp [donor, reply, zero] <;> omega
    obtain ⟨rle, db, ds, rs, bal⟩ := facts
    exact finish jump otherPass plan places values off rle hg hj db ds rs bal

private theorem erase_info (l : List (Fin m)) (k : Fin m) :
    l.length ≤ (l.erase k).length + 1 ∧ ((l.erase k).length < l.length → k ∈ l) := by
  by_cases hk : k ∈ l
  · rw [List.length_erase_of_mem hk]
    exact ⟨by omega, fun _ => hk⟩
  · rw [List.erase_of_not_mem hk]
    omega

/-- Remove the companion and the second-row pair from the large columns.
    Only when all three were present and distinct is an extra question needed. -/
theorem solo_impossible (large : Large c E d) (ok : AdaptiveAtMost c R (vote c u v) d)
    (jump : Jump c R u E z i j a) (otherPass : Other c z v i p q) : False := by
  let W := ((E.erase a).erase p).erase q
  have mem (k : Fin m) : k ∈ W ↔ k ≠ q ∧ k ≠ p ∧ k ≠ a ∧ k ∈ E := by
    unfold W
    rw [((large.nd.erase a).erase p).mem_erase_iff,
        (large.nd.erase a).mem_erase_iff, large.nd.mem_erase_iff]
  obtain ⟨l₁, first⟩ := erase_info E a
  obtain ⟨l₂, second⟩ := erase_info (E.erase a) p
  obtain ⟨l₃, third⟩ := erase_info ((E.erase a).erase p) q
  have size := large.len
  have two := large.two
  have count : d ≤ W.length + 1 := by unfold W; omega
  have nd : (i :: W).Nodup := List.nodup_cons.mpr
    ⟨fun h => jump.mi ((mem i).mp h).2.2.2, ((large.nd.erase a).erase p).erase q⟩
  have ma : a ∉ i :: W := by simp [jump.ai, mem]
  have mj : j ∉ i :: W := by simp [jump.ij.symm, jump.mj, mem]
  have mp : p ∉ i :: W := by simp [otherPass.pi, mem]
  have mq : q ∉ i :: W := by simp [otherPass.qi, mem]
  have room (k : Fin m) (hk : k ∈ i :: W) : z i + 1 ≤ c k := by
    rcases List.mem_cons.mp hk with rfl | hw
    · exact jump.room
    · exact Nat.le_trans jump.room (large.dom k ((mem k).mp hw).2.2.2 i jump.mi)
  obtain ⟨L, last, perm, _⟩ := split_last (W.map z) (by rw [List.length_map]; omega)
  have len := perm.length_eq
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at len
  have sum : (W.map z).sum = L.sum + last := by
    rw [← perm.sum_nat, List.sum_append]
    simp
  have small (n : Nat) (hn : n ∈ L ++ [last]) : n ≤ min (z i) (z a) := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hn)
    obtain ⟨_, _, ka, ke⟩ := (mem k).mp hk
    exact jump.small k (fun e => jump.mi (e ▸ ke)) ka
  have low := small last (by simp)
  have rest : ∀ n ∈ L, n ≤ min (z i) (z a) :=
    fun n hn => small n (List.mem_append.mpr (.inl hn))
  have standard (b : Bool) (extra : b = true → a ∉ i :: W ∧ z i + 2 ≤ z a ∧
      p ≠ a ∧ p ≠ j ∧ z i + 1 ≤ c p) :
      (i :: W).length + b.toNat ≤ d := by
    apply plan_bound ok jump otherPass (L := L) (last := last)
    refine ⟨nd, List.mem_cons_self, mj, mp, mq, room, ?_, ?_, low, .inl ⟨ma, rest⟩, extra⟩
    · simp only [List.length_cons]
      omega
    · rw [List.map_cons, List.sum_cons, sum]
      omega
  have base := standard false (by simp)
  simp at base
  have tight : W.length + 1 = d := by omega
  unfold W at tight
  have ha := first (by omega)
  obtain ⟨pa, hp⟩ := large.nd.mem_erase_iff.mp (second (by omega))
  obtain ⟨_, hq⟩ := (large.nd.erase a).mem_erase_iff.mp (third (by omega))
  have qa := (large.nd.mem_erase_iff.mp hq).1
  have high (k : Fin m) (hk : k ∈ E) : z i + 1 ≤ c k :=
    Nat.le_trans jump.room (large.dom k hk i jump.mi)
  by_cases fits : z a ≤ z i + 1
  · -- Use the first answer in the enlarged set as the new companion.
    have plan : Plan c z i j a p q (a :: i :: W) (z a :: L) last false := by
      refine ⟨List.nodup_cons.mpr ⟨ma, nd⟩, by simp, by simp [jump.aj.symm, mj],
        by simp [pa, mp], by simp [qa, mq], ?_, ?_, ?_, low,
        .inr ⟨List.mem_cons_self, fits, L, rfl, rest⟩, by simp⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hm
        · exact high _ ha
        · exact room k hm
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, sum]
        omega
    have h := plan_bound ok jump otherPass plan
    simp at h
    omega
  · -- Every query is needed inside the variable set, leaving a and p hidden.
    have pj : p ≠ j := fun eq => jump.mj (eq ▸ hp)
    have h := standard true (fun _ => ⟨ma, by omega, pa, pj, high p hp⟩)
    simp at h
    omega

#print axioms solo_impossible

end Transfers.Solo
