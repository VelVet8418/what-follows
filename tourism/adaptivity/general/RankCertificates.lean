import RankSharp

/-!
# Certificate size in the matching family

The observed list may depend on the particular feasible row. Any a
distinct positive entries suffice in the shorter-rank row. On a passing
table every certificate must contain at least a observations.
-/

namespace Transfers

variable {m : Nat}

/-- The answers at x on Q force the same decision on every completion. -/
def Certificate (c : Row m) (R : Nat) (f : Row m → Bool) (x : Row m)
    (Q : List (Fin m)) : Prop :=
  ∀ y, Feasible c R y → Agree Q x y → f x = f y

/-- Each feasible row may use its own list of at most n questions. -/
def CertificatesAtMost (c : Row m) (R : Nat) (f : Row m → Bool) (n : Nat) : Prop :=
  ∀ x, Feasible c R x → ∃ Q, Q.length ≤ n ∧ Certificate c R f x Q

namespace Match

variable {a p q : Nat} {c x y : Row m} {o : Fin m}
  {H B U Q : List (Fin m)}

def positives (x : Row m) : List (Fin m) :=
  (List.finRange m).filter (fun t => decide (0 < x t))

private theorem mem_positive {t : Fin m} : t ∈ positives x ↔ 0 < x t := by
  simp [positives]

private theorem positive_nd (x : Row m) : (positives x).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange m)

private theorem on_support (nd : Q.Nodup) (outside : ∀ t, t ∉ Q → x t = 0) :
    (Q.map x).sum = total x := by
  have zeros : ∀ t ∈ (List.finRange m).filter (fun t => !decide (t ∈ Q)), x t = 0 :=
    fun t ht => outside t (by simpa using ht)
  rw [total_eq_partial_add nd, List.map_congr_left (g := fun _ => 0) zeros]
  simp [List.map_const', List.sum_replicate_nat]

private theorem exhausted (nd : Q.Nodup) (reached : total x ≤ (Q.map x).sum)
    (t : Fin m) (ht : t ∉ Q) : x t = 0 := by
  have upper := total_eq_partial_add (List.nodup_cons.mpr ⟨ht, nd⟩) x
  rw [List.map_cons, List.sum_cons] at upper
  omega

/-- Even the largest a-1 capacities have sum strictly below the row total. -/
theorem enough_positives (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) : a ≤ (positives x).length := by
  have ordinary (T : List (Fin m)) (miss : o ∉ T) : (T.map x).sum ≤ T.length * (a + 1) := by
    have cell (t) (ht : t ∈ T) : x t ≤ a + 1 := by
      have cap := hx.1 t
      rcases fam.member t with rfl | th | tb | tu
      · exact False.elim (miss ht)
      · rw [fam.ch t th] at cap
        exact cap
      · rw [fam.cb t tb] at cap
        omega
      · rw [fam.cu t tu] at cap
        omega
    have := mass_sum_le (y := fun _ => a + 1) cell
    simpa only [List.map_const', List.sum_replicate_nat] using this
  have sum : ((positives x).map x).sum = a * (a + 1) := by
    rw [on_support (positive_nd x) (by
      intro t mt
      have no : ¬ 0 < x t := fun ht => mt (mem_positive.mpr ht)
      omega)]
    exact hx.2
  apply Nat.le_of_not_gt
  intro short
  by_cases marked : o ∈ positives x
  · have bound := ordinary ((positives x).erase o) (positive_nd x).not_mem_erase
    have len := List.length_erase_of_mem marked
    have pos := List.length_pos_of_mem marked
    have gap := Nat.mul_le_mul_right (a + 1)
      (show ((positives x).erase o).length + 2 ≤ a by omega)
    rw [Nat.add_mul] at gap
    have cap := hx.1 o
    rw [fam.co] at cap
    rw [((List.perm_cons_erase marked).map x).sum_nat, List.map_cons, List.sum_cons] at sum
    omega
  · have bound := ordinary (positives x) marked
    have gap := Nat.mul_le_mul_right (a + 1) (show (positives x).length + 1 ≤ a by omega)
    rw [Nat.succ_mul] at gap
    omega

/-- Passing the first test forces its a witnesses to exhaust the first row. -/
theorem passing_count (fam : Family c a p q o H B U) (hx : Feasible c (totalX a) x)
    (yes : decision c a p x = true) : (positives x).length = a := by
  unfold decision at yes
  obtain ⟨T, nd, len, gt⟩ := (voteN_true.mp yes).1
  unfold capX at gt
  have reached : total x ≤ (T.map x).sum := by rw [hx.2]; omega
  have sub : positives x ⊆ T := by
    intro t ht
    apply Decidable.byContradiction
    intro miss
    have := exhausted nd reached t miss
    have := mem_positive.mp ht
    omega
  exact Nat.le_antisymm (Nat.le_trans ((positive_nd x).length_le_of_subset sub)
    (Nat.le_of_eq len)) (enough_positives fam hx)

/-- If either completion passes, the a observed positive entries
    leave no mass in any other column. -/
private theorem pin (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) (hy : Feasible c (totalX a) y)
    (nd : Q.Nodup) (len : Q.length = a) (pos : ∀ t ∈ Q, 0 < x t)
    (same : Agree Q x y) (yes : decision c a p x = true) : x = y := by
  have count := passing_count fam hx yes
  have zero (t : Fin m) (miss : t ∉ Q) : x t = 0 := by
    by_cases eq : x t = 0
    · exact eq
    have sub : t :: Q ⊆ positives x := by
      intro i hi
      apply mem_positive.mpr
      rcases List.mem_cons.mp hi with rfl | iq
      · omega
      · exact pos i iq
    have := (List.nodup_cons.mpr ⟨miss, nd⟩).length_le_of_subset sub
    rw [List.length_cons] at this
    omega
  have reached : total y ≤ (Q.map y).sum := by
    rw [← List.map_congr_left same, on_support nd zero, hx.2, hy.2]
    exact Nat.le_refl _
  funext t
  by_cases hit : t ∈ Q
  · exact same t hit
  · exact (zero t hit).trans (exhausted nd reached t hit).symm

theorem positive_certificate (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) (nd : Q.Nodup) (len : Q.length = a)
    (pos : ∀ t ∈ Q, 0 < x t) : Certificate c (totalX a) (decision c a p) x Q := by
  intro y hy same
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    exact (congrArg (decision c a p) (pin fam hx hy nd len pos same yes).symm).trans yes
  · intro yes
    have py (t) (ht : t ∈ Q) : 0 < y t := by rw [← same t ht]; exact pos t ht
    have eq := pin fam hy hx nd len py (fun t ht => (same t ht).symm) yes
    exact (congrArg (decision c a p) eq.symm).trans yes

/-- If fewer than a answers are known, one occupied column is hidden.
    A hidden empty column of capacity at least two is also available.
    Moving a unit there contradicts the full-or-empty passing condition. -/
theorem passing_lower (fam : Family c a p q o H B U) (hx : Feasible c (totalX a) x)
    (yes : decision c a p x = true)
    (cert : Certificate c (totalX a) (decision c a p) x Q) : a ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  have count := passing_count fam hx yes
  obtain ⟨i, hi, iq⟩ := untouched (Q := Q) (positive_nd x) (by omega)
  obtain ⟨miss, nd⟩ := List.nodup_cons.mp fam.nd
  have nonunits : (o :: (H ++ B)).Nodup := List.nodup_cons.mpr
    ⟨fun hit => miss (List.mem_append.mpr (.inl hit)), (List.nodup_append.mp nd).1⟩
  have space : (Q ++ positives x).length < (o :: (H ++ B)).length := by
    rw [List.length_append, List.length_cons, List.length_append, fam.lh, fam.lb]
    have := fam.ap
    have := fam.pq
    omega
  obtain ⟨j, hj, hidden⟩ := untouched nonunits space
  rw [List.mem_append, not_or] at hidden
  have ij : i ≠ j := fun eq => hidden.2 (eq ▸ hi)
  have occupied := mem_positive.mp hi
  have empty : x j = 0 := by
    have : ¬ 0 < x j := fun h => hidden.2 (mem_positive.mpr h)
    omega
  have big : 2 ≤ c j := by
    have := fam.two
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [fam.co]
      omega
    rcases List.mem_append.mp hj with th | tb
    · rw [fam.ch _ th]
      omega
    · rw [fam.cb _ tb]
      omega
  obtain ⟨y, hy, _, yj, off⟩ := fill_pair (B := [i, j]) (r := x)
    (s := x i - 1) (t := 1) hx (by simp [ij]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) (Nat.le_trans (Nat.sub_le _ _) (hx.1 i))
    (by omega) (by simp [empty]; omega)
  have same : Agree Q x y := fun t ht =>
    (off t (fun eq => iq (eq ▸ ht)) (fun eq => hidden.1 (eq ▸ ht))).symm
  have := passing_full fam hy ((cert y hy same).symm.trans yes) j
  omega

private theorem exists_yes (fam : Family c a p q o H B U) :
    ∃ x, Feasible c (totalX a) x ∧ decision c a p x = true := by
  have two := fam.two
  have ap := fam.ap
  have nonempty : H ≠ [] := by
    intro eq
    have len := fam.lh
    rw [eq, List.length_nil] at len
    omega
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil H nonempty
  have no : o ∉ H := by
    intro ho
    have := fam.ch o ho
    have := fam.co
    omega
  obtain ⟨x, y, hx, hy, _, flip⟩ := fam.high_edge hi no
  by_cases yes : decision c a p x = true
  · exact ⟨x, hx, yes⟩
  refine ⟨y, hy, ?_⟩
  apply Decidable.byContradiction
  intro neither
  exact flip ((Bool.eq_false_iff.mpr yes).trans (Bool.eq_false_iff.mpr neither).symm)

/-- The smallest uniform bound on the input-specific certificates is a. -/
theorem certificate_max (fam : Family c a p q o H B U) (n : Nat) :
    CertificatesAtMost c (totalX a) (decision c a p) n ↔ a ≤ n := by
  constructor
  · intro bound
    obtain ⟨x, hx, yes⟩ := exists_yes fam
    obtain ⟨Q, len, cert⟩ := bound x hx
    exact Nat.le_trans (passing_lower fam hx yes cert) len
  · intro bound x hx
    have take := List.take_sublist a (positives x)
    have len := List.length_take_of_le (enough_positives fam hx)
    exact ⟨(positives x).take a, Nat.le_trans (Nat.le_of_eq len) bound,
      positive_certificate fam hx (take.nodup (positive_nd x)) len
        (fun t ht => mem_positive.mp (take.subset ht))⟩

/-- Every passing input attains the maximum, including both passing types. -/
theorem passing_exact (fam : Family c a p q o H B U)
    (hx : Feasible c (totalX a) x) (yes : decision c a p x = true) (n : Nat) :
    (∃ Q, Q.length ≤ n ∧ Certificate c (totalX a) (decision c a p) x Q) ↔ a ≤ n := by
  constructor
  · rintro ⟨Q, short, cert⟩
    exact Nat.le_trans (passing_lower fam hx yes cert) short
  · intro enough
    exact (certificate_max fam n).mpr enough x hx

/-- The fixed optimum also equals the shortest sufficient prefix in
    every order of nonincreasing capacity, with ties allowed. -/
theorem prefix_example (fam : Family c a p q o H B U) {order : List (Fin m)}
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i)) :
    PrefixMinimum c (totalX a) (decision c a p) order (1 + p + q) := by
  have works := prefix_sufficient_of_order (u := capX a) (v := capY a p)
    fam.pos fam.two (Nat.le_trans fam.two fam.ap) perm sorted (adaptive_example fam).1
  have len : 1 + q + max a p = 1 + p + q := by have := fam.ap; omega
  rw [len] at works
  refine ⟨works, ?_⟩
  intro n ok
  have bound := (fixed_example fam).1 _ ok
  rw [List.length_take] at bound
  omega

end Match

variable {c : Row m} {R S h k n : Nat} {u v : Int}

private theorem exchange_certificates (balance : R + S = total c)
    (works : CertificatesAtMost c R (voteN c h k u v) n) :
    CertificatesAtMost c S (voteN c k h v u) n := by
  have comp (x : Row m) (hx : Feasible c S x) : Feasible c R (other c x) := by
    have input := other_feasible hx
    rw [show total c - S = R by omega] at input
    exact input
  have output (x : Row m) (hx : Feasible c S x) :
      voteN c h k u v (other c x) = voteN c k h v u x := by
    rw [Bool.eq_iff_iff, voteN_true, voteN_true, PassN, PassN, other_other hx]
    exact and_comm
  intro x hx
  obtain ⟨Q, len, cert⟩ := works _ (comp x hx)
  refine ⟨Q, len, ?_⟩
  intro y hy same
  have agree : Agree Q (other c x) (other c y) :=
    fun t ht => congrArg (c t - ·) (same t ht)
  exact (output x hx).symm.trans ((cert _ (comp y hy) agree).trans (output y hy))

theorem reverse_certificates (balance : R + S = total c) :
    CertificatesAtMost c R (voteN c h k u v) n ↔
    CertificatesAtMost c S (voteN c k h v u) n :=
  ⟨exchange_certificates balance, exchange_certificates (by omega)⟩

open Match

/-- In either rank order the same instance attains all three budgets. -/
theorem matching_measures (h k q : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (hq : max h k ≤ q) :
    let p := max h k
    ∃ (c : Row (1 + p + q + p)) (R : Nat) (u v : Int),
      (∀ t, 0 < c t) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) (1 + p + q) ∧
      AdaptiveMinimum c R (voteN c h k u v) (1 + q) ∧
      ∀ n, CertificatesAtMost c R (voteN c h k u v) n ↔ min h k ≤ n := by
  dsimp only
  by_cases hk : h ≤ k
  · rw [Nat.max_eq_right hk] at hq ⊢
    rw [Nat.min_eq_left hk]
    obtain ⟨o, H, B, U, fam⟩ := matching_layout h k q hx hk hq
    exact ⟨_, _, capX h, capY h k, fam.pos, fam.nontrivial.1, fam.nontrivial.2,
      fixed_example fam, adaptive_example fam, certificate_max fam⟩
  · have kh : k ≤ h := by omega
    rw [Nat.max_eq_left kh] at hq ⊢
    rw [Nat.min_eq_right kh]
    obtain ⟨o, H, B, U, fam⟩ := matching_layout k h q hy kh hq
    obtain ⟨lo, hi⟩ := fam.nontrivial
    let c := matching_capacity k h q
    have bound := Nat.le_of_lt hi
    obtain ⟨hf, ha⟩ := reverse_minima (u := capX k) (v := capY k h) bound
      (fixed_example fam) (adaptive_example fam)
    refine ⟨c, total c - totalX k, capY k h, capX k, fam.pos, ?_, ?_, hf, ha, ?_⟩
    · unfold c
      omega
    · unfold c
      omega
    · intro n
      exact (reverse_certificates (h := k) (k := h) (Nat.add_sub_of_le bound)).symm.trans
        (certificate_max fam n)

#print axioms Match.enough_positives
#print axioms Match.positive_certificate
#print axioms Match.passing_lower
#print axioms Match.certificate_max
#print axioms Match.passing_exact
#print axioms Match.prefix_example
#print axioms reverse_certificates
#print axioms matching_measures

end Transfers
