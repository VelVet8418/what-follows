import Family
import ScheduleTools

/-!
# Classification of all passing rows in the matching family

The first peak must exhaust the entire first-row total. If the distinguished
column is occupied, the second peak forces every high column to be empty in
the first row. In each case equality in a sum of upper bounds identifies
all occupied columns.
-/

namespace Transfers.Match

variable {m a p q : Nat} {c x : Row m} {o : Fin m}
  {H B U S : List (Fin m)}

/-- One full distinguished column and n full candidates give the required
total when there are a occupied columns altogether. -/
theorem chosen_total {n a : Nat} (h : n + 1 = a) : 2 * a + n * a = totalX a := by
  have eq : n * a + a = a * a := by
    rw [← Nat.succ_mul]
    exact congrArg (· * a) h
  unfold totalX
  rw [Nat.mul_succ]
  omega

/-- Attaining a common upper bound on the sum forces equality at each place. -/
private theorem block_bound {b : Nat} (le : ∀ t ∈ S, x t ≤ b) :
    (S.map x).sum ≤ S.length * b ∧
    (S.length * b ≤ (S.map x).sum → ∀ t ∈ S, x t = b) := by
  induction S with
  | nil => simp
  | cons j S ih =>
    have first := le j List.mem_cons_self
    obtain ⟨rest, full⟩ := ih (fun t ht => le t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    constructor
    · omega
    · intro lower t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · omega
      · exact full (by omega) t hm

private theorem block_sum {b : Nat} (eq : ∀ t ∈ S, x t = b) :
    (S.map x).sum = S.length * b := by
  rw [List.map_congr_left (g := fun _ => b) eq]
  simp [List.map_const', List.sum_replicate_nat]

private theorem exhausted (hx : Feasible c (totalX a) x) (nd : S.Nodup)
    (large : totalX a ≤ (S.map x).sum) :
    (S.map x).sum = totalX a ∧ ∀ t, t ∉ S → x t = 0 := by
  have bound (L : List (Fin m)) (ld : L.Nodup) : (L.map x).sum ≤ totalX a := by
    have := total_eq_partial_add ld x
    have := hx.2
    omega
  refine ⟨Nat.le_antisymm (bound S nd) large, ?_⟩
  intro t ht
  have := bound (t :: S) (List.nodup_cons.mpr ⟨ht, nd⟩)
  rw [List.map_cons, List.sum_cons] at this
  omega

private theorem reverse_subset (nd : S.Nodup) (sub : S ⊆ H) (len : S.length = H.length) :
    H ⊆ S := by
  intro t ht
  apply Decidable.byContradiction
  intro miss
  have nd' := List.nodup_cons.mpr ⟨miss, nd⟩
  have sub' : t :: S ⊆ H := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht
    · exact sub hi
  have := nd'.length_le_of_subset sub'
  rw [List.length_cons] at this
  omega

private theorem ordinary (fam : Family c a p q o H B U) (t : Fin m) (ne : t ≠ o) :
    c t ≤ a + 1 := by
  rcases (fam.member t).resolve_left ne with th | tb | tu
  · exact Nat.le_of_eq (fam.ch t th)
  · rw [fam.cb t tb]
    omega
  · rw [fam.cu t tu]
    omega

/-- Once the distinguished column has at least a+1 first-row units, the
only way the other row can pass is to reach a+1 on all p high columns. -/
private theorem high_empty (fam : Family c a p q o H B U) (large : a + 1 ≤ x o)
    (above : AboveN (other c x) p (capY a p)) : ∀ t ∈ H, x t = 0 := by
  obtain ⟨Y, nd, len, big⟩ := above
  have bound (t) (_ : t ∈ Y) : other c x t ≤ a + 1 := by
    by_cases eq : t = o
    · subst t
      rw [other, fam.co]
      omega
    · exact Nat.le_trans (Nat.sub_le ..) (ordinary fam t eq)
  have full := (block_bound bound).2 (by
    rw [len]
    unfold capY at big
    omega)
  have sub : Y ⊆ H := by
    intro t ht
    have hit := full t ht
    unfold other at hit
    have := fam.two
    rcases fam.member t with rfl | th | tb | tu
    · rw [fam.co] at hit
      omega
    · exact th
    · rw [fam.cb t tb] at hit
      omega
    · rw [fam.cu t tu] at hit
      omega
  have back := reverse_subset nd sub (len.trans fam.lh.symm)
  intro t ht
  have hit := full t (back ht)
  rw [other, fam.ch t ht] at hit
  omega

private theorem necessary (fam : Family c a p q o H B U) (hx : Feasible c (totalX a) x)
    (pass : PassN c a p (capX a) (capY a p) x) :
    (x o = 0 ∧ High x a H) ∨ (x o = 2 * a ∧ Chosen x a B) := by
  obtain ⟨W, nd, len, large⟩ := pass.1
  unfold capX at large
  obtain ⟨sum, outside⟩ := exhausted hx nd (by omega)
  have two := fam.two
  by_cases empty : x o = 0
  · have bound (t) (_ : t ∈ W) : x t ≤ a + 1 := by
      by_cases eq : t = o
      · rw [eq, empty]
        omega
      · exact Nat.le_trans (hx.1 t) (ordinary fam t eq)
    have full := (block_bound bound).2 (by rw [len, sum]; exact Nat.le_refl _)
    refine .inl ⟨empty, W, nd, len, ?_, full⟩
    intro t ht
    have eq := full t ht
    have ct := hx.1 t
    rcases fam.member t with rfl | th | tb | tu
    · omega
    · exact th
    · rw [fam.cb _ tb] at ct
      omega
    · rw [fam.cu _ tu] at ct
      omega
  have occupied : o ∈ W := Decidable.byContradiction fun h => empty (outside o h)
  let S := W.erase o
  have miss : o ∉ S := nd.not_mem_erase
  have count : S.length + 1 = a := (List.perm_cons_erase occupied).length_eq.symm.trans len
  have split : x o + (S.map x).sum = totalX a :=
    (((List.perm_cons_erase occupied).map x).sum_nat).symm.trans sum
  have bound (t) (ht : t ∈ S) : x t ≤ a + 1 :=
    Nat.le_trans (hx.1 t) (ordinary fam t (fun e => miss (e ▸ ht)))
  have heavy : a + 1 ≤ x o := by
    have eq : S.length * (a + 1) + (a + 1) = totalX a := by
      rw [← Nat.succ_mul]
      exact congrArg (· * (a + 1)) count
    have := (block_bound bound).1
    omega
  have zero := high_empty fam heavy pass.2
  have tight (t) (ht : t ∈ S) : x t ≤ a := by
    have ct := hx.1 t
    rcases fam.member t with rfl | th | tb | tu
    · exact False.elim (miss ht)
    · rw [zero t th]
      omega
    · rw [fam.cb _ tb] at ct
      exact ct
    · rw [fam.cu _ tu] at ct
      omega
  have co := hx.1 o
  rw [fam.co] at co
  have total := chosen_total count
  obtain ⟨rest, saturated⟩ := block_bound tight
  have full := saturated (by omega)
  refine .inr ⟨by omega, S, nd.erase o, count, ?_, full⟩
  intro t ht
  have eq := full t ht
  have ct := hx.1 t
  rcases fam.member t with rfl | th | tb | tu
  · exact False.elim (miss ht)
  · have := zero t th
    omega
  · exact tb
  · rw [fam.cu _ tu] at ct
    omega

/-- With the distinguished column empty, use it in the second row
together with every unused high column and a-1 candidates. -/
private theorem high_other (fam : Family c a p q o H B U) (xo : x o = 0)
    (nd : S.Nodup) (len : S.length = a) (sub : S ⊆ H)
    (outside : ∀ t, t ∉ S → x t = 0) :
    AboveN (other c x) p (capY a p) := by
  obtain ⟨miss, body⟩ := List.nodup_cons.mp fam.nd
  obtain ⟨hb, _, _⟩ := List.nodup_append.mp body
  obtain ⟨hd, bd, disjoint⟩ := List.nodup_append.mp hb
  let used := fun t : Fin m => decide (t ∈ S)
  let T := H.filter (fun t => !used t)
  let C := B.take (a - 1)
  have perm : (H.filter used).Perm S := by
    rw [List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hd) nd]
    intro t
    exact ⟨fun ht => of_decide_eq_true (List.mem_filter.mp ht).2,
      fun ht => List.mem_filter.mpr ⟨sub ht, by simp [used, ht]⟩⟩
  have count : a + T.length = p := by
    have e := (List.filter_append_perm used H).length_eq
    rw [List.length_append, perm.length_eq, len, fam.lh] at e
    exact e
  have cl : C.length + 1 = a := by
    have := fam.two
    have := Nat.le_trans fam.ap fam.pq
    have quota : a - 1 ≤ B.length := by rw [fam.lb]; omega
    unfold C
    rw [List.length_take_of_le quota]
    omega
  have th : T ⊆ H := List.filter_sublist.subset
  have cb : C ⊆ B := (List.take_sublist ..).subset
  have unique : (o :: (T ++ C)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
      ⟨List.filter_sublist.nodup hd, (List.take_sublist ..).nodup bd, ?_⟩⟩
    · intro hit
      apply miss
      apply List.mem_append.mpr
      left
      rcases List.mem_append.mp hit with ht | hc
      · exact List.mem_append.mpr (.inl (th ht))
      · exact List.mem_append.mpr (.inr (cb hc))
    · exact fun i hi j hj => disjoint i (th hi) j (cb hj)
  have yt (i) (hi : i ∈ T) : other c x i = a + 1 := by
    have off : i ∉ S := by simpa [used] using (List.mem_filter.mp hi).2
    rw [other, fam.ch _ (th hi), outside _ off, Nat.sub_zero]
  have yc (i) (hi : i ∈ C) : other c x i = a := by
    have off : i ∉ S := fun e => disjoint _ (sub e) _ (cb hi) rfl
    rw [other, fam.cb _ (cb hi), outside _ off, Nat.sub_zero]
  have yo : other c x o = 2 * a := by rw [other, fam.co, xo, Nat.sub_zero]
  refine ⟨o :: (T ++ C), unique, ?_, ?_⟩
  · rw [List.length_cons, List.length_append]
    omega
  · have prod := congrArg (· * (a + 1)) count
    rw [Nat.add_mul] at prod
    have eq := chosen_total cl
    unfold totalX at eq
    rw [List.map_cons, List.sum_cons, yo, List.map_append, List.sum_append,
      block_sum yt, block_sum yc]
    unfold capY
    omega

private theorem chosen_data (fam : Family c a p q o H B U) (xo : x o = 2 * a)
    (nd : S.Nodup) (len : S.length + 1 = a) (sub : S ⊆ B)
    (full : ∀ t ∈ S, x t = a) :
    (o :: S).Nodup ∧ ((o :: S).map x).sum = totalX a := by
  have miss : o ∉ S := by
    intro hit
    exact (List.nodup_cons.mp fam.nd).1
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (sub hit)))))
  refine ⟨List.nodup_cons.mpr ⟨miss, nd⟩, ?_⟩
  rw [List.map_cons, List.sum_cons, xo, block_sum full]
  exact chosen_total len

/-- A full distinguished column and full candidates leave all p high
columns available to the second row. -/
private theorem chosen_other (fam : Family c a p q o H B U) (sub : S ⊆ B)
    (outside : ∀ t, t ∉ o :: S → x t = 0) : AboveN (other c x) p (capY a p) := by
  have hd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp fam.nd).2).1).1
  have full (t) (ht : t ∈ H) : other c x t = a + 1 := by
    have off : t ∉ o :: S := by
      intro hit
      have ch := fam.ch t ht
      have := fam.two
      rcases List.mem_cons.mp hit with rfl | ts
      · rw [fam.co] at ch
        omega
      · rw [fam.cb t (sub ts)] at ch
        omega
    rw [other, fam.ch t ht, outside t off, Nat.sub_zero]
  refine ⟨H, hd, fam.lh, ?_⟩
  rw [block_sum full, fam.lh]
  unfold capY
  omega

/-- Both alternatives are sufficient on their own, since all unspecified
first-row positions must be zero by the prescribed total. -/
theorem classify (fam : Family c a p q o H B U) (hx : Feasible c (totalX a) x) :
    decision c a p x = true ↔
      (x o = 0 ∧ High x a H) ∨ (x o = 2 * a ∧ Chosen x a B) := by
  rw [decision, voteN_true]
  constructor
  · exact necessary fam hx
  rintro (⟨xo, S, nd, len, sub, full⟩ | ⟨xo, S, nd, len, sub, full⟩)
  · have eq : (S.map x).sum = totalX a :=
      (block_sum full).trans (congrArg (· * (a + 1)) len)
    have outside := (exhausted hx nd (Nat.le_of_eq eq.symm)).2
    exact ⟨⟨S, nd, len, by unfold capX; omega⟩, high_other fam xo nd len sub outside⟩
  · obtain ⟨nd', eq⟩ := chosen_data fam xo nd len sub full
    have outside := (exhausted hx nd' (Nat.le_of_eq eq.symm)).2
    exact ⟨⟨o :: S, nd', len, by unfold capX; omega⟩, chosen_other fam sub outside⟩

/-- Every disclosed value in a passing row is either zero or the public
capacity of its column. This applies to all feasible rows. -/
theorem passing_full (fam : Family c a p q o H B U) (hx : Feasible c (totalX a) x)
    (yes : decision c a p x = true) (t : Fin m) : x t = 0 ∨ x t = c t := by
  rcases (classify fam hx).mp yes with
    ⟨_, S, nd, len, sub, full⟩ | ⟨xo, S, nd, len, sub, full⟩
  · by_cases hit : t ∈ S
    · exact .inr ((full t hit).trans (fam.ch t (sub hit)).symm)
    have eq : (S.map x).sum = totalX a :=
      (block_sum full).trans (congrArg (· * (a + 1)) len)
    exact .inl ((exhausted hx nd (Nat.le_of_eq eq.symm)).2 t hit)
  · by_cases hit : t ∈ o :: S
    · rcases List.mem_cons.mp hit with rfl | ts
      · exact .inr (xo.trans fam.co.symm)
      · exact .inr ((full t ts).trans (fam.cb t (sub ts)).symm)
    obtain ⟨nd', eq⟩ := chosen_data fam xo nd len sub full
    exact .inl ((exhausted hx nd' (Nat.le_of_eq eq.symm)).2 t hit)

#print axioms chosen_total
#print axioms classify
#print axioms passing_full

end Transfers.Match
