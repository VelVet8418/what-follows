import HigherDuel

/-!
# Positive assignments with the high entry last

The two sets in the comparison have a common part and one distinct
column each. When the mass suffices, use fixed entries of at least two.
Otherwise use a common list of ones followed by twos in query order.
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat}

def Packing (c : Row m) (N : Nat) (S : List (Fin m)) (r : Rule m) : Prop :=
  ∀ Q, Q.Nodup → ¬ S ⊆ Q →
    ∃ x : Row m, (S.map x).sum = N ∧ (∀ a ∈ S, 1 ≤ x a ∧ x a ≤ c a) ∧
      (∃ a ∈ S, a ∉ Q ∧ 2 ≤ x a) ∧
      ∀ P i L, Q = P ++ i :: L → i ∈ S → x i = r P i

variable {c x : Row m} {N d : Nat} {S A Q : List (Fin m)} {a b : Fin m}

theorem missing (miss : ¬ S ⊆ Q) : ∃ a ∈ S, a ∉ Q := by
  apply Classical.byContradiction
  intro no
  exact miss fun {a} ha => Decidable.byContradiction fun h => no ⟨a,ha,h⟩

theorem fixed_pack (fit : ∀ a ∈ S, 2 ≤ x a ∧ x a ≤ c a) (sum : (S.map x).sum = N) :
    Packing c N S (fun _ => x) := by
  intro Q _ miss
  obtain ⟨a,ha,aq⟩ := missing miss
  exact ⟨x,sum,fun a h => ⟨Nat.le_trans (by decide) (fit a h).1,(fit a h).2⟩,
    ⟨a,ha,aq,(fit a ha).1⟩,fun _ _ _ _ _ => rfl⟩

private theorem ordered_pack (nd : S.Nodup) (fit : ∀ a ∈ S, 2 ≤ c a) {M : List Nat}
    (len : S.length = M.length+1) (sum : (M ++ [2]).sum = N)
    (vals : ∀ t ∈ M, 1 ≤ t ∧ t ≤ 2) :
    Packing c N S (fun P _ => offer S (M ++ [2]) P) := by
  intro Q nq miss
  obtain ⟨a,T,x,pm,given,_,xa,last,_⟩ := supply_last (fun _ => 0) nd nq len 2
  have all : (S.map x).Perm (M ++ [2]) := by
    have p := ((inOrder_perm nd nq).symm.map x)
    unfold Supplies at given
    rw [given] at p
    exact p
  refine ⟨x,all.sum_nat.trans sum,?_,⟨a,pm.subset List.mem_cons_self,
    fun e => miss (last e),by omega⟩,fun _ _ _ eq h => given.reply eq h⟩
  intro i hi
  have := fit i hi
  have mem := all.subset (List.mem_map_of_mem (f := x) hi)
  rcases List.mem_append.mp mem with hit | hit
  · have := vals _ hit
    omega
  have := List.mem_singleton.mp hit
  omega

theorem seen_without (absent : a ∉ Q) (S : List (Fin m)) :
    seen (a :: S) Q = seen S Q := by
  induction Q with
  | nil => rfl
  | cons i Q ih =>
    simp only [List.mem_cons,not_or] at absent
    have eq := ih absent.2
    unfold seen at eq ⊢
    rw [List.filter_cons,List.filter_cons,eq]
    simp only [List.mem_cons,Ne.symm absent.1,false_or]

private theorem large_packs (nd : A.Nodup) (fresh : a ∉ A) (outside : b ∉ A)
    (fit : ∀ t ∈ A, 2 ≤ c t) (ca : 2 ≤ c a) (cb : 2 ≤ c b)
    (one : N ≤ c a + (A.map c).sum) (two : N ≤ c b + (A.map c).sum)
    (mass : 2*(A.length+1) ≤ N) :
    ∃ r t, Packing c N (a :: A) r ∧ Packing c N (b :: A) t ∧ compatible a b r t := by
  let n := min (A.map c).sum (N-2)
  have lower : (A.map fun _ => 2).sum ≤ n := by
    have := min_sum fit
    rw [List.map_const',List.sum_replicate_nat]
    unfold n
    omega
  obtain ⟨y,sum,bounds,_⟩ := allocate_bounded nd (fun _ => 0) (fun _ => 2) c n
    fit lower (Nat.min_le_left ..)
  let x : Row m := fun i => if i ∈ A then y i else N-n
  have same (i) (hi : i ∈ A) : x i = y i := by simp [x,hi]
  have run (i) (miss : i ∉ A) (room : 2 ≤ c i) (ample : N ≤ c i + (A.map c).sum) :
      Packing c N (i :: A) (fun _ => x) := by
    have entry : x i = N-n := by simp [x,miss]
    apply fixed_pack
    · intro j hj
      rcases List.mem_cons.mp hj with e | ja
      · rw [e,entry]
        unfold n
        omega
      rw [same j ja]
      exact bounds j ja
    rw [List.map_cons,List.sum_cons,entry,List.map_congr_left same,sum]
    unfold n
    omega
  exact ⟨_,_,run a fresh ca one,run b outside cb two,fun _ _ _ _ => rfl⟩

theorem two_packs (nd : A.Nodup) (fresh : a ∉ A) (outside : b ∉ A)
    (fit : ∀ t ∈ A, 2 ≤ c t) (ca : 2 ≤ c a) (cb : 2 ≤ c b)
    (one : N ≤ c a + (A.map c).sum) (two : N ≤ c b + (A.map c).sum)
    (mass : A.length+1 < N) :
    ∃ r t, Packing c N (a :: A) r ∧ Packing c N (b :: A) t ∧ compatible a b r t := by
  by_cases large : 2*(A.length+1) ≤ N
  · exact large_packs nd fresh outside fit ca cb one two large
  let M := List.replicate (2*(A.length+1)-N) 1 ++ List.replicate (N-(A.length+1)-1) 2
  have len : M.length = A.length := by
    simp only [M,List.length_append,List.length_replicate]
    omega
  have sum : (M ++ [2]).sum = N := by
    simp only [M,List.sum_append,List.sum_replicate_nat,List.sum_cons,List.sum_nil]
    omega
  have vals (t) (ht : t ∈ M) : 1 ≤ t ∧ t ≤ 2 := by
    simp [M] at ht
    omega
  have run (i) (miss : i ∉ A) (cap : 2 ≤ c i) :
      Packing c N (i :: A) (fun P _ => offer (i :: A) (M ++ [2]) P) := by
    apply ordered_pack (List.nodup_cons.mpr ⟨miss,nd⟩) _ (by rw [List.length_cons,len]) sum vals
    intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e ▸ cap) (fit j)
  refine ⟨_,_,run a fresh ca,run b outside cb,?_⟩
  intro P i ma mb
  have ap : a ∉ P := fun h => ma (by simp [h])
  have bp : b ∉ P := fun h => mb (by simp [h])
  simp only [offer,seen_without ap A,seen_without bp A]

end Transfers.Higher
