import TriFrame
import SingleShape
import Strategies

/-!
# Transfer sums and peak witnesses

We keep the original oriented endpoints and the attaining minimum.
The transfer and threshold arguments specialize the proof of WitnessN.
-/

namespace Transfers.Triple.Jump

variable {m : Nat} {c x z w : Row m} {R h : Nat} {u : Int}
variable {i j : Fin m}

/-- The net change on a duplicate-free list is one unit for the
recipient minus one unit for the donor, when present. -/
theorem transfer_sum {L : List (Fin m)} (tr : Transfer i j z w) (nd : L.Nodup) :
    (L.map z).sum + (if j ∈ L then 1 else 0) =
    (L.map w).sum + (if i ∈ L then 1 else 0) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨ht, hd⟩ := List.nodup_cons.mp nd
    have eq := ih hd
    by_cases ti : t = i
    · subst t
      have := tr.loss
      simp [ht, tr.distinct.symm] at eq ⊢
      omega
    by_cases tj : t = j
    · subst t
      have := tr.gain
      simp [ht, tr.distinct] at eq ⊢
      omega
    have := tr.off t ti tj
    simp [Ne.symm ti, Ne.symm tj]
    omega

private theorem cut_sum {L : List (Fin m)} (hi : i ∈ L) (x : Row m) :
    (L.map x).sum = x i + ((L.erase i).map x).sum := by
  simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hi).map x).sum_nat

private theorem capped {L : List (Fin m)} (fail : ¬ AboveN z h u)
    (nd : L.Nodup) (len : L.length = h) : (↑(L.map z).sum : Int) ≤ u :=
  Int.le_of_not_gt fun lt => fail ⟨L, nd, len, lt⟩

/-- A crossing witness contains the recipient and omits the donor. -/
private theorem crossing (tr : Transfer j i z w)
    (fail : ¬ AboveN z h u) (pass : AboveN w h u) :
    ∃ A : List (Fin m), A.Nodup ∧ A.length + 1 = h ∧ i ∉ A ∧ j ∉ A ∧
      (↑(z i + (A.map z).sum) : Int) = u := by
  obtain ⟨W, nd, len, big⟩ := pass
  have bound := capped fail nd len
  have delta := transfer_sum tr nd
  have hi : i ∈ W := by
    apply Decidable.byContradiction
    intro miss
    rw [ite_eq_right miss] at delta
    omega
  have mj : j ∉ W := by
    intro hj
    rw [ite_eq_left hi, ite_eq_left hj] at delta
    omega
  rw [ite_eq_left hi, ite_eq_right mj] at delta
  refine ⟨W.erase i, nd.erase i, (List.perm_cons_erase hi).length_eq.symm.trans len,
    nd.not_mem_erase, fun e => mj (List.mem_of_mem_erase e), ?_⟩
  rw [← cut_sum hi z]
  omega

/-- An h-set attaining the integer cap contains all cells strictly larger
than its minimum. Otherwise replacing a minimum cell would exceed the cap. -/
private theorem cap_threshold {L : List (Fin m)} (fail : ¬ AboveN z h u)
    (nd : L.Nodup) (len : L.length = h) (ne : L ≠ [])
    (cap : (↑(L.map z).sum : Int) = u) :
    ∃ s, s ∈ L.map z ∧ (∀ k ∈ L, s ≤ z k) ∧ (∀ k, k ∉ L → z k ≤ s) := by
  have ne' : L.map z ≠ [] := fun e => ne (List.map_eq_nil_iff.mp e)
  obtain ⟨hs, low⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne')
  refine ⟨(L.map z).min ne', hs, fun k hk => low _ (List.mem_map_of_mem hk), ?_⟩
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hs
  intro t ht
  have fresh : t ∉ L.erase r := fun e => ht (List.mem_of_mem_erase e)
  have altND : (t :: L.erase r).Nodup := List.nodup_cons.mpr ⟨fresh, nd.erase r⟩
  have altLen : (t :: L.erase r).length = h := (List.perm_cons_erase hr).length_eq.symm.trans len
  have bound := capped fail altND altLen
  rw [List.map_cons, List.sum_cons] at bound
  rw [cut_sum hr z] at cap
  omega

theorem extract_cross (hw : Feasible c R w) (tr : Transfer j i z w)
    (fail : ¬ AboveN z h u) (pass : AboveN w h u) : ∃ A s, Cross c z h u i j A s := by
  obtain ⟨A, nd, len, mi, mj, cap⟩ := crossing tr fail pass
  have nd' : (i :: A).Nodup := List.nodup_cons.mpr ⟨mi, nd⟩
  have cap' : (↑((i :: A).map z).sum : Int) = u := by simpa using cap
  obtain ⟨s, att, low, small⟩ := cap_threshold fail nd' len (by simp) cap'
  have pos : 0 < z j := by
    rw [tr.loss]
    exact Nat.zero_lt_succ _
  have room : z i + 1 ≤ c i := tr.gain ▸ hw.1 i
  exact ⟨A, s, nd, len, mi, mj, pos, room, cap, att, low i List.mem_cons_self,
    fun t ht => low t (List.mem_cons_of_mem _ ht),
    fun t ti ta => small t (by simp [ti, ta])⟩

#print axioms extract_cross

end Transfers.Triple.Jump
