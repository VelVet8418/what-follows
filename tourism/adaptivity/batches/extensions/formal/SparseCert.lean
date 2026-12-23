import RankCertificates
import BatchFrame

/-!
# Certificates from sparse accepting rows

The label can be any Boolean function. If every passing row has at most
h positive positions, every input has a certificate of size at most h.
If some passing row has h entries of size at least two and at least h
empty positions of positive capacity, this is tight.
-/
namespace Transfers.SparseCert

open Match (positives)
variable {m R h k n : Nat} {c x y : Row m} {f : Row m → Bool}
  {Q W : List (Fin m)} {i : Fin m}

def Sparse (c : Row m) (R : Nat) (f : Row m → Bool) (h : Nat) : Prop :=
  ∀ x, Feasible c R x → f x = true → (positives x).length ≤ h

private theorem pos : i ∈ positives x ↔ 0 < x i := by simp [positives]

private theorem nd (x : Row m) : (positives x).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange m)

private theorem saturated (unique : Q.Nodup) (reached : total x ≤ (Q.map x).sum)
    (i) (miss : i ∉ Q) : x i = 0 := by
  have bound := total_eq_partial_add (List.nodup_cons.mpr ⟨miss,unique⟩) x
  rw [List.map_cons,List.sum_cons] at bound
  omega

private theorem determined (hx : Feasible c R x) (hy : Feasible c R y)
    (unique : Q.Nodup) (off : ∀ i, i ∉ Q → x i = 0) (same : Agree Q x y) : x = y := by
  have full : total x = (Q.map x).sum := by
    rw [total_eq_partial_add unique]
    have zeros : ∀ t ∈ (List.finRange m).filter (fun t => !decide (t ∈ Q)), x t = 0 :=
      fun t ht => off t (by simpa using ht)
    rw [List.map_congr_left (g := fun _ => 0) zeros]
    simp [List.map_const',List.sum_replicate_nat]
  have totalY : total y ≤ (Q.map y).sum := by
    rw [← List.map_congr_left same,← full,hx.2,hy.2]
    exact Nat.le_refl _
  funext i
  by_cases mem : i ∈ Q
  · exact same i mem
  exact (off i mem).trans (saturated unique totalY i mem).symm

private theorem pin (s : Sparse c R f h) (hx : Feasible c R x) (hy : Feasible c R y)
    (unique : Q.Nodup) (len : Q.length = h) (sub : Q ⊆ positives x)
    (same : Agree Q x y) (yes : f x = true) : x = y := by
  apply determined hx hy unique _ same
  intro i miss
  apply Nat.eq_zero_of_not_pos
  intro val
  have more : i :: Q ⊆ positives x := List.cons_subset.mpr ⟨pos.mpr val,sub⟩
  have bound := (List.nodup_cons.mpr ⟨miss,unique⟩).length_le_of_subset more
  rw [List.length_cons,len] at bound
  exact Nat.not_succ_le_self _ (Nat.le_trans bound (s x hx yes))

theorem upper (s : Sparse c R f h) : CertificatesAtMost c R f h := by
  intro x hx
  by_cases few : (positives x).length ≤ h
  · refine ⟨_,few,?_⟩
    intro y hy same
    have eq := determined hx hy (nd x) (fun i miss =>
      Nat.eq_zero_of_not_pos (fun val => miss (pos.mpr val))) same
    exact congrArg f eq
  have sub := List.take_sublist h (positives x)
  have unique := sub.nodup (nd x)
  have len := List.length_take_of_le (Nat.le_of_not_ge few)
  refine ⟨_,Nat.le_of_eq len,?_⟩
  intro y hy same
  have suby : (positives x).take h ⊆ positives y := by
    intro i hi
    apply pos.mpr
    rw [← same i hi]
    exact pos.mp (sub.subset hi)
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    rw [← pin s hx hy unique len sub.subset same yes]
    exact yes
  · intro yes
    rw [← pin s hy hx unique len suby (fun i hi => (same i hi).symm) yes]
    exact yes

theorem whole {u v : Int} (threshold : (R : Int) ≤ u+1) :
    Sparse c R (voteN c h k u v) h := by
  intro x hx yes
  obtain ⟨W,unique,len,gt⟩ := (voteN_true.mp yes).1
  have reached : total x ≤ (W.map x).sum := by rw [hx.2]; omega
  have sub : positives x ⊆ W := by
    intro i hi
    apply Decidable.byContradiction
    intro miss
    exact Nat.ne_of_gt (pos.mp hi) (saturated unique reached i miss)
  exact Nat.le_trans ((nd x).length_le_of_subset sub) (Nat.le_of_eq len)

private theorem omitted (unique : W.Nodup) (len : Q.length < W.length) :
    ∃ i ∈ W, i ∉ Q := by
  apply Classical.byContradiction
  intro no
  have sub : W ⊆ Q := by
    intro i hi
    exact Decidable.byContradiction (fun miss => no ⟨i,hi,miss⟩)
  exact Nat.not_le_of_lt len (unique.length_le_of_subset sub)

/-- A list of h donors and a list of h empty recipients force h reads. -/
theorem exact_cost {A Z : List (Fin m)} (s : Sparse c R f h)
    (hx : Feasible c R x) (yes : f x = true)
    (da : A.Nodup) (la : A.length = h) (big : ∀ i ∈ A, 2 ≤ x i)
    (dz : Z.Nodup) (lz : h ≤ Z.length) (empty : ∀ j ∈ Z, x j = 0 ∧ 0 < c j) (n : Nat) :
    CertificatesAtMost c R f n ↔ h ≤ n := by
  constructor
  · intro works
    obtain ⟨Q,within,cert⟩ := works x hx
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨i,hi,mi⟩ := omitted da (Q := Q) (by omega)
    obtain ⟨j,hj,mj⟩ := omitted dz (Q := Q) (by omega)
    obtain ⟨zero,room⟩ := empty j hj
    have away : j ∉ A := fun belongs => by have := big j belongs; omega
    have neq : i ≠ j := fun eq => away (eq ▸ hi)
    have large := big i hi
    obtain ⟨y,hy,tr⟩ := Batch.move_unit hx neq (by omega) (by omega)
    have pass : f y = true := (cert y hy (Batch.transfer_agree tr mi mj)).symm.trans yes
    have sub : j :: A ⊆ positives y := by
      intro a ha
      apply pos.mpr
      rcases List.mem_cons.mp ha with rfl | member
      · have := tr.gain
        omega
      by_cases eq : a = i
      · subst a
        have := tr.loss
        omega
      have diff : a ≠ j := fun e => away (e ▸ member)
      rw [← tr.off a eq diff]
      have := big a member
      omega
    have bound := (List.nodup_cons.mpr ⟨away,da⟩).length_le_of_subset sub
    rw [List.length_cons,la] at bound
    exact Nat.not_succ_le_self _ (Nat.le_trans bound (s y hy pass))
  · intro enough z hz
    obtain ⟨q,len,cert⟩ := upper s z hz
    exact ⟨q,Nat.le_trans len enough,cert⟩

#print axioms upper
#print axioms whole
#print axioms exact_cost

end Transfers.SparseCert
