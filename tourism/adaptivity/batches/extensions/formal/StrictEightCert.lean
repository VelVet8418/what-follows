import StrictEight
import SparseCert

/-!
# Certificate cost with a positive first slack

For an arbitrary rank h, if passage allows at most t units outside
the witnessing set, there are at most h+t positive positions. The
eight-column example attains this bound at h=3 and t=1.
-/
namespace Transfers.SparseCert
open Match (positives)

private theorem positive_count {m : Nat} (x : Row m) (L : List (Fin m)) :
    (L.filter (fun i => decide (0 < x i))).length ≤ (L.map x).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases pos : 0 < x i
    · simp only [List.filter_cons,pos,decide_true,ite_true,List.length_cons,
        List.map_cons,List.sum_cons]
      omega
    · have zero : x i = 0 := by omega
      simpa [List.filter_cons,zero] using ih

theorem with_slack {m R h k t : Nat} {c : Row m} {u v : Int}
    (bound : (R : Int) ≤ u + 1 + t) : Sparse c R (voteN c h k u v) (h+t) := by
  intro x hx yes
  obtain ⟨W,unique,len,gt⟩ := (voteN_true.mp yes).1
  let L := (List.finRange m).filter (fun i => !decide (i ∈ W))
  let A := L.filter (fun i => decide (0 < x i))
  have split : R = (W.map x).sum + (L.map x).sum :=
    hx.2.symm.trans (total_eq_partial_add unique x)
  have small : A.length ≤ (L.map x).sum := positive_count x L
  have sub : positives x ⊆ W ++ A := by
    intro i hi
    by_cases inside : i ∈ W
    · exact List.mem_append_left _ inside
    have pos : 0 < x i := by simpa [positives] using hi
    apply List.mem_append_right
    simp [A,L,inside,pos]
  have nd : (positives x).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have le := nd.length_le_of_subset sub
  rw [List.length_append] at le
  omega

theorem cost_with_slack {m R h k t : Nat} {c : Row m} {u v : Int}
    (bound : (R : Int) ≤ u + 1 + t) :
    CertificatesAtMost c R (voteN c h k u v) (h+t) :=
  upper (with_slack bound)

#print axioms cost_with_slack
end Transfers.SparseCert

namespace Transfers.Rounds.StrictEight
open Eight (choose chosen)

private theorem checked :
    game.endTest 0 (unpack challenge) true = true ∧
    (∀ a ∈ counters, game.endTest 0 (unpack a) false = true) ∧
    (∀ k ∈ List.range 4, ∀ Q ∈ choose k (List.finRange 8),
      ∃ a ∈ counters, Q.map (unpack challenge) = Q.map (unpack a)) := by
  decide +kernel

theorem certificates (n : Nat) : CertificatesAtMost game.c game.R game.f n ↔ 4 ≤ n := by
  constructor
  · intro enough
    apply Classical.byContradiction
    intro small
    have yes := Game.endTest_ok (by decide) checked.1
    obtain ⟨q,len,ok⟩ := enough _ yes.1.1
    let U := (List.finRange 8).filter fun i => decide (i ∈ q)
    have same (i) : i ∈ U ↔ i ∈ q := by simp [U]
    have sub : U.Sublist (List.finRange 8) := List.filter_sublist
    have le := (sub.nodup (List.nodup_finRange _)).length_le_of_subset
      (show U ⊆ q from fun i h => (same i).mp h)
    obtain ⟨a,mem,eq⟩ := checked.2.2 U.length (List.mem_range.mpr (by omega)) U (chosen sub)
    have no := Game.endTest_ok (by decide) (checked.2.1 a mem)
    have bad := ok _ no.1.1 (fun i hi => answers_eq_iff.mp eq i ((same i).mpr hi))
    rw [yes.2,no.2] at bad
    contradiction
  · intro enough x hx
    have upper : CertificatesAtMost game.c game.R game.f 4 :=
      SparseCert.cost_with_slack (h := 3) (k := 3) (t := 1)
        (u := (game.u : Int)-1) (v := (game.v : Int)-1) (by decide)
    obtain ⟨q,len,ok⟩ := upper x hx
    exact ⟨q,Nat.le_trans len enough,ok⟩

#print axioms certificates
end Transfers.Rounds.StrictEight
