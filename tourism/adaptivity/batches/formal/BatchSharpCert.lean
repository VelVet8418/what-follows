import BatchSharpHard
import RankCertificates

/-!
# The maximum certificate size is two in the sharp family

Any two observed positive entries either exhaust the five units or
preclude every passing completion. At an allocation of three and two
to B and C, a single observation is insufficient.
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

private theorem pin (hx : Feasible c 5 x) (hy : Feasible c 5 y) (ij : i ≠ j)
    (pi : 0 < x i) (pj : 0 < x j) (ei : x i = y i) (ej : x j = y j)
    (pass : vote c 4 5 x = true) : x = y := by
  have first := (vote_true.mp pass).1
  have zero (k) (ki : k ≠ i) (kj : k ≠ j) : x k = 0 :=
    Nat.eq_zero_of_not_pos fun pk => no_three hx ij ki.symm kj.symm pi pj pk first
  have sum : x i + x j = 5 := by
    have off (k) (hk : k ∉ [i,j]) : x k = 0 := by
      simp at hk
      exact zero k hk.1 hk.2
    have := Batch.total_supported (by simp [ij]) off
    simpa [hx.2] using this.symm
  funext k
  by_cases ki : k = i
  · rw [ki,ei]
  by_cases kj : k = j
  · rw [kj,ej]
  exact (zero k ki kj).trans (exhausted hy ij (by omega) ki kj).symm

theorem two_positive (hx : Feasible c 5 x) (ij : i ≠ j) (pi : 0 < x i) (pj : 0 < x j) :
    Certificate c 5 (vote c 4 5) x [i,j] := by
  intro y hy same
  have ei := same i (by simp)
  have ej := same j (by simp)
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    rw [← pin hx hy ij pi pj ei ej yes]
    exact yes
  · intro yes
    rw [← pin hy hx ij (by omega) (by omega) ei.symm ej.symm yes]
    exact yes

namespace Family

variable (fam : Family c q A B C E G)
include fam

private theorem upper_certificates : CertificatesAtMost c 5 (vote c 4 5) 2 := by
  intro x hx
  have one : ∃ i, 0 < x i := by
    apply Classical.byContradiction
    intro none
    have off (i) (_ : i ∉ ([] : List (Fin m))) : x i = 0 :=
      Nat.eq_zero_of_not_pos fun h => none ⟨i,h⟩
    have := Batch.total_supported (by simp) off
    simp [hx.2] at this
  obtain ⟨i, pi⟩ := one
  have two : ∃ j, i ≠ j ∧ 0 < x j := by
    apply Classical.byContradiction
    intro none
    have off (j) (hj : j ∉ [i]) : x j = 0 :=
      Nat.eq_zero_of_not_pos fun h => none ⟨j, Ne.symm (by simpa using hj), h⟩
    have eq := Batch.total_supported (by simp) off
    simp [hx.2] at eq
    have le : c i ≤ 4 := by
      by_cases ia : i = A
      · simp [ia, fam.ca]
      exact Nat.le_trans (fam.cap_non_a ia) (by decide)
    have := hx.1 i
    omega
  obtain ⟨j,ij,pj⟩ := two
  exact ⟨[i,j], Nat.le_refl _, two_positive hx ij pi pj⟩

private theorem lower_bc (hx : Feasible c 5 x) (xb : x B = 3) (xc : x C = 2)
    (cert : Certificate c 5 (vote c 4 5) x Q) : 2 ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i, hi, mi⟩ := untouched (Q := Q) (show [B,C].Nodup by simp [fam.bc]) short
  obtain ⟨j, hj, mj⟩ := untouched (Q := Q) (show [A,E].Nodup by simp [fam.ae]) short
  have xj : x j = 0 := by
    rcases (show j = A ∨ j = E by simpa using hj) with rfl | rfl
    · exact exhausted hx fam.bc (by omega) fam.ab fam.ac
    · exact exhausted hx fam.bc (by omega) fam.be.symm fam.ce_ne.symm
  obtain ⟨k,ik,xi,xk⟩ : ∃ k, i ≠ k ∧ 2 ≤ x i ∧ 2 ≤ x k := by
    rcases (show i = B ∨ i = C by simpa using hi) with rfl | rfl
    · exact ⟨C, fam.bc, by omega, by omega⟩
    · exact ⟨B, fam.bc.symm, by omega, by omega⟩
  have ij : i ≠ j := by intro e; subst i; omega
  have jk : j ≠ k := by intro e; subst k; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ij (by omega) (by rw [xj]; exact fam.pos _)
  have pass := vote_true.mpr (fam.pass_bc hx (by omega))
  have yes := (cert y hy (Batch.transfer_agree tr mi mj)).symm.trans pass
  have := tr.loss
  have := tr.gain
  have := tr.off k ik.symm jk.symm
  exact no_three hy ij ik jk (by omega) (by omega) (by omega) (vote_true.mp yes).1

theorem certificate_max (n : Nat) : CertificatesAtMost c 5 (vote c 4 5) n ↔ 2 ≤ n := by
  constructor
  · intro ok
    let x : Row m := fun k => if k = B then 3 else if k = C then 2 else 0
    have xb : x B = 3 := by simp [x]
    have xc : x C = 2 := by simp [x, fam.bc.symm]
    have hx : Feasible c 5 x := by
      constructor
      · intro k
        by_cases kb : k = B
        · simp [kb, xb, fam.cb]
        by_cases kc : k = C
        · simp [kc, xc, fam.cc]
        simp [x,kb,kc]
      · have off (k) (hk : k ∉ [B,C]) : x k = 0 := by
          simp at hk
          simp [x,hk]
        rw [Batch.total_supported (by simp [fam.bc]) off]
        simp [xb,xc]
    obtain ⟨Q,len,cert⟩ := ok x hx
    exact Nat.le_trans (fam.lower_bc hx xb xc cert) len
  · intro le x hx
    obtain ⟨Q,len,cert⟩ := fam.upper_certificates x hx
    exact ⟨Q, Nat.le_trans len le, cert⟩

end Family

#print axioms two_positive
#print axioms Family.certificate_max

end Transfers.BatchSharp
