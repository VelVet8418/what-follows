import ThirdTargets

/-!
# Three positions at the full total and a second peak of any rank

For leading capacities c_i, c_j put w = max(2,R-c_i-c_j). If R is
at least six and k other positions have total capacity at least V+w,
a fixed list costs at most one more query than any correct tree.
Here V = v+1. No bound on m or on the capacities is used.
-/
namespace Transfers.ThirdPosition

variable {m R d k w z D B F : Nat} {c : Row m} {v : Int}
variable {W : List (Fin m)} {i j : Fin m}

private theorem near_end (d : Nat) (large : m ≤ d+2) (i : Fin m) (c : Row m) (R : Nat)
    (f : Row m → Bool) : ∃ Q, Sufficient c R f Q ∧ Q.length ≤ d+1 := by
  let Q := (List.finRange m).erase i
  refine ⟨Q,sufficient_iff_covers.mpr ?_,?_⟩
  · rintro a b ⟨_,_,_,_,tr,_⟩
    by_cases ai : a = i
    · have ne : b ≠ i := by rw [← ai]; exact tr.distinct.symm
      exact .inr ((List.mem_erase_of_ne ne).mpr (List.mem_finRange b))
    exact .inl ((List.mem_erase_of_ne ai).mpr (List.mem_finRange a))
  rw [show Q = (List.finRange m).erase i from rfl,List.length_erase_of_mem (List.mem_finRange i),
    List.length_finRange]
  omega

theorem fixed (pos : ∀ l, 0 < c l) (lead : Capacity.Leading c 2 z [i,j])
    (mass : 6 ≤ R) (amount : w = max 2 (R - (c i + c j)))
    (nw : W.Nodup) (len : W.length = k) (hi : i ∉ W) (hj : j ∉ W)
    (slack : v + ↑w < (↑(W.map c).sum : Int))
    (tree : AdaptiveAtMost c R (voteN c 3 k (↑R - 1) v) d) :
    ∃ Q, Sufficient c R (voteN c 3 k (↑R - 1) v) Q ∧ Q.length ≤ d+1 := by
  by_cases small : d ≤ 1
  · obtain ⟨Q,ok,bound⟩ := depth_one tree small
    exact ⟨Q,ok,by omega⟩
  by_cases large : m ≤ d+2
  · exact near_end d large i c R _
  let E := Targets c i j w
  refine ⟨i :: j :: E,ask_targets pos lead amount k v,?_⟩
  by_cases few : E.length ≤ 1
  · rw [List.length_cons,List.length_cons]; omega
  have ij : i ≠ j := by simpa using lead.nd
  have nd : (i :: j :: E).Nodup := all_nd ij c w
  have clean := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  obtain ⟨p,hp,_⟩ := untouched (Q := []) clean (by simp; omega)
  obtain ⟨pi,pj,wp⟩ := target.mp hp
  have upper := lead.lo p (by simp [pi,pj])
  have left := lead.hi i (by simp)
  have right := lead.hi j (by simp)
  let a := min (c i) (R-w-2)
  let b := R-w-a
  have aa : 2 ≤ a ∧ a ≤ c i := by unfold a; omega
  have bb : 2 ≤ b ∧ b ≤ c j := by unfold b a; omega
  have sum : a+b+w = R := by unfold b a; omega
  have good : Test c R k v i j a b w E := by
    refine ⟨pos,nd,aa.1,bb.1,by omega,?_⟩
    intro l hl
    exact viable nd hl aa.2 bb.2 (target.mp hl).2.2 sum nw len hi hj slack
  exact good.lower (by omega) (by omega) tree

theorem gap (pos : ∀ l, 0 < c l) (lead : Capacity.Leading c 2 z [i,j])
    (mass : 6 ≤ R) (amount : w = max 2 (R - (c i + c j)))
    (nw : W.Nodup) (len : W.length = k) (hi : i ∉ W) (hj : j ∉ W)
    (slack : v + ↑w < (↑(W.map c).sum : Int))
    (tree : AdaptiveMinimum c R (voteN c 3 k (↑R - 1) v) D)
    (batch : TwoBatchMinimum c R (voteN c 3 k (↑R - 1) v) B)
    (list : Minimum c R (voteN c 3 k (↑R - 1) v) F) :
    B ≤ D+1 ∧ F ≤ D+1 := by
  obtain ⟨Q,ok,len⟩ := fixed pos lead mass amount nw len hi hj slack tree.1
  exact ⟨Nat.le_trans (batch.2 _ (two_batch_of_sufficient ok)) len,
    Nat.le_trans (list.1 Q ok) len⟩

#print axioms fixed
#print axioms gap

end Transfers.ThirdPosition
