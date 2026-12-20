import Init

/-!
# Unit transfers and fixed questions

The first row has public sum `R` and coordinate bounds `c`. The other row
is determined coordinatewise by subtraction. Querying a column reveals
one coordinate. The Boolean function is arbitrary on feasible rows.
-/

namespace Transfers

abbrev Row (m : Nat) := Fin m → Nat
variable {m : Nat}

def total (x : Row m) : Nat := ((List.finRange m).map x).sum

def Feasible (c : Row m) (R : Nat) (x : Row m) : Prop :=
  (∀ i, x i ≤ c i) ∧ total x = R

/-- From `x` to `y`, the donor `i` loses one and the recipient `j` gains one. -/
structure Transfer (i j : Fin m) (x y : Row m) : Prop where
  distinct : i ≠ j
  loss : x i = y i + 1
  gain : y j = x j + 1
  off : ∀ k, k ≠ i → k ≠ j → x k = y k

def Edge (c : Row m) (R : Nat) (f : Row m → Bool) (i j : Fin m) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ Transfer i j x y ∧ f x ≠ f y

def Agree (q : List (Fin m)) (x y : Row m) : Prop :=
  ∀ k ∈ q, x k = y k

def Sufficient (c : Row m) (R : Nat) (f : Row m → Bool) (q : List (Fin m)) : Prop :=
  ∀ x y, Feasible c R x → Feasible c R y → Agree q x y → f x = f y

def Covers (c : Row m) (R : Nat) (f : Row m → Bool) (q : List (Fin m)) : Prop :=
  ∀ i j, Edge c R f i j → i ∈ q ∨ j ∈ q

variable {c x y z : Row m} {R : Nat} {f : Row m → Bool}
variable {i j k : Fin m} {q : List (Fin m)}

private theorem split_sum {l : List (Fin m)} (hi : i ∈ l) (x : Row m) :
    (l.map x).sum = x i + ((l.erase i).map x).sum := by
  simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hi).map x).sum_nat

private theorem sum_le (h : ∀ k, x k ≤ y k) (l : List (Fin m)) :
    (l.map x).sum ≤ (l.map y).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h k) ih

/-- Equal sums and distinct rows guarantee a coordinate above target. -/
private theorem above (h : total x = total y) (ne : x ≠ y) : ∃ i, y i < x i := by
  by_cases e : ∃ i, y i < x i
  · exact e
  have le : ∀ k, x k ≤ y k := fun k => Nat.le_of_not_gt (fun hk => e ⟨k, hk⟩)
  apply False.elim
  apply ne
  funext k
  unfold total at h
  rw [split_sum (List.mem_finRange k) x, split_sum (List.mem_finRange k) y] at h
  have := sum_le le ((List.finRange m).erase k)
  have := le k
  omega

/-- Cancel every summand except the two that can change. -/
private theorem balance (ne : i ≠ j) (off : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    total x + y i + y j = total y + x i + x j := by
  have hi := List.mem_finRange i
  have hj := (List.mem_erase_of_ne ne.symm).mpr (List.mem_finRange j)
  have same : (((List.finRange m).erase i).erase j).map x =
      (((List.finRange m).erase i).erase j).map y := by
    apply List.map_congr_left
    intro k hk
    apply off k
    · intro h
      subst k
      exact (List.nodup_finRange m).not_mem_erase (List.mem_of_mem_erase hk)
    · intro h
      subst k
      exact ((List.nodup_finRange m).erase i).not_mem_erase hk
  unfold total
  rw [split_sum hi x, split_sum hi y, split_sum hj x, split_sum hj y, same]
  omega

private def move (x : Row m) (i j : Fin m) : Row m := fun k =>
  if k = i then x k - 1 else if k = j then x k + 1 else x k

private theorem can_move (hx : Feasible c R x) (ne : i ≠ j) (pos : 0 < x i)
    (room : x j < c j) : Feasible c R (move x i j) ∧ Transfer i j x (move x i j) := by
  have step : Transfer i j x (move x i j) := by
    refine ⟨ne, ?_, ?_, ?_⟩
    · simp [move, Nat.sub_add_cancel pos]
    · simp [move, ne.symm]
    · intro k hi hj
      simp [move, hi, hj]
  refine ⟨⟨?_, ?_⟩, step⟩
  · intro k
    have hk := hx.1 k
    unfold move
    split
    · omega
    · split
      · subst k
        omega
      · exact hk
  · have := balance ne step.off
    have := step.loss
    have := step.gain
    have := hx.2
    omega

/-- Total surplus above the target. A move toward the target removes exactly one. -/
private def surplus (x y : Row m) := total (fun k => x k - y k)

private theorem surplus_drop (step : Transfer i j x z) (hi : y i < x i) (hj : x j < y j) :
    surplus z y + 1 = surplus x y := by
  have rest := balance (x := fun k => x k - y k) (y := fun k => z k - y k)
    step.distinct (fun k a b => congrArg (· - y k) (step.off k a b))
  have := step.loss
  have := step.gain
  unfold surplus
  omega

/-- If a transcript admits opposite answers, it admits such a pair separated
by one transfer between unasked coordinates, still matching the transcript. -/
theorem local_flip {x : Row m} (hx : Feasible c R x) (hy : Feasible c R y)
    (same : Agree q x y) (flip : f x ≠ f y) :
    ∃ i j, i ∉ q ∧ j ∉ q ∧ ∃ a b, Feasible c R a ∧ Feasible c R b ∧
      Agree q a y ∧ Agree q b y ∧ Transfer i j a b ∧ f a ≠ f b := by
  have ne : x ≠ y := fun h => flip (congrArg f h)
  have sums := hx.2.trans hy.2.symm
  obtain ⟨i, hi⟩ := above sums ne
  obtain ⟨j, hj⟩ := above sums.symm ne.symm
  have distinct : i ≠ j := by
    intro e
    subst j
    omega
  have missI : i ∉ q := fun h => (Nat.ne_of_lt hi) (same i h).symm
  have missJ : j ∉ q := fun h => (Nat.ne_of_lt hj) (same j h)
  obtain ⟨hz, step⟩ := can_move hx distinct (by omega) (Nat.lt_of_lt_of_le hj (hy.1 j))
  have next : Agree q (move x i j) y := by
    intro k hk
    have ki : k ≠ i := fun e => missI (e ▸ hk)
    have kj : k ≠ j := fun e => missJ (e ▸ hk)
    exact (step.off k ki kj).symm.trans (same k hk)
  by_cases eq : f x = f (move x i j)
  · exact local_flip hz hy next (fun e => flip (eq.trans e))
  · exact ⟨i, j, missI, missJ, x, _, hx, hz, same, next, step, eq⟩
termination_by surplus x y
decreasing_by
  have := surplus_drop step hi hj
  omega

/-- A fixed list determines every decision exactly when it hits every flip edge. -/
theorem sufficient_iff_covers : Sufficient c R f q ↔ Covers c R f q := by
  constructor
  · rintro works i j ⟨x, y, hx, hy, step, flip⟩
    by_cases hi : i ∈ q
    · exact .inl hi
    by_cases hj : j ∈ q
    · exact .inr hj
    apply False.elim
    apply flip
    apply works x y hx hy
    intro k hk
    exact step.off k (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk))
  · intro cover x y hx hy same
    by_cases eq : f x = f y
    · exact eq
    obtain ⟨i, j, hi, hj, a, b, ha, hb, _, _, step, flip⟩ := local_flip hx hy same eq
    exact False.elim ((cover i j ⟨a, b, ha, hb, step, flip⟩).elim hi hj)

theorem Edge.symm (h : Edge c R f i j) : Edge c R f j i := by
  obtain ⟨a, b, ha, hb, step, flip⟩ := h
  exact ⟨b, a, hb, ha, ⟨step.distinct.symm, step.gain, step.loss,
    fun t tj ti => (step.off t ti tj).symm⟩, flip.symm⟩

private theorem unchanged (h : ¬ Edge c R f i j) (hx : Feasible c R x)
    (hy : Feasible c R y) (step : Transfer i j x y) : f x = f y :=
  Decidable.byContradiction (fun flip => h ⟨x, y, hx, hy, step, flip⟩)

/-- A positive intermediate capacity permits routing in at least one order. -/
theorem nonedge_trans (pos : 0 < c j) (left : ¬ Edge c R f i j)
    (right : ¬ Edge c R f j k) : ¬ Edge c R f i k := by
  by_cases ij : i = j
  · subst i
    exact right
  by_cases jk : j = k
  · subst k
    exact left
  rintro ⟨x, y, hx, hy, step, flip⟩
  apply flip
  by_cases room : x j < c j
  · -- First move i → j, then j → k.
    obtain ⟨hz, p⟩ := can_move hx ij (by have := step.loss; omega) room
    apply (unchanged left hx hz p).trans
    apply unchanged right hz hy
    refine ⟨jk, ?_, ?_, ?_⟩
    · rw [p.gain, step.off j (Ne.symm ij) jk]
    · rw [step.gain, p.off k step.distinct.symm (Ne.symm jk)]
    · intro t tj tk
      by_cases ti : t = i
      · subst t
        exact Nat.add_right_cancel (p.loss.symm.trans step.loss)
      · exact (p.off t ti tj).symm.trans (step.off t ti tk)
  · -- The intermediate column is full. First move j → k, then i → j.
    have space : x k < c k := by
      have := step.gain
      have := hy.1 k
      omega
    obtain ⟨hz, p⟩ := can_move hx jk (by omega) space
    apply (unchanged right hx hz p).trans
    apply unchanged left hz hy
    refine ⟨ij, ?_, ?_, ?_⟩
    · rw [← p.off i ij step.distinct, step.loss]
    · rw [← step.off j (Ne.symm ij) jk, p.loss]
    · intro t ti tj
      by_cases tk : t = k
      · subst t
        exact p.gain.trans step.gain.symm
      · exact (p.off t tj tk).symm.trans (step.off t ti tk)

/-- There are no loops, so the complement relation already includes equality. -/
theorem nonedge_equivalence (pos : ∀ t, 0 < c t) :
    Equivalence (fun i j => ¬ Edge c R f i j) where
  refl _ := by
    rintro ⟨_, _, _, _, step, _⟩
    exact step.distinct rfl
  symm h e := h e.symm
  trans := fun {i j k} => nonedge_trans (pos j)

/- Enumerating the finite box supplies decidability for counting the classes.
   No efficiency claim is made for this enumeration. -/
private def box : {n : Nat} → Row n → List (Row n)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, c => (List.range (c 0 + 1)).flatMap fun a =>
      (box (fun i : Fin n => c i.succ)).map fun t =>
        fun i => Fin.cases (motive := fun _ => Nat) a t i

private theorem mem_box (h : ∀ i, x i ≤ c i) : x ∈ box c := by
  induction m with
  | zero =>
    rw [box, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [box, List.mem_flatMap]
    refine ⟨x 0, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)), ?_⟩
    refine List.mem_map.mpr ⟨fun i => x i.succ,
      ih (c := fun i => c i.succ) (fun i => h i.succ), ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem move_eq (step : Transfer i j x y) : move x i j = y := by
  funext t
  by_cases ti : t = i
  · subst t
    simp [move, step.loss]
  by_cases tj : t = j
  · subst t
    simp [move, step.distinct.symm, step.gain]
  simp [move, ti, tj, step.off t ti tj]

instance edgeDecidable : Decidable (Edge c R f i j) := by
  apply decidable_of_iff (∃ x ∈ box c, (∀ t, x t ≤ c t) ∧ total x = R ∧
    i ≠ j ∧ 0 < x i ∧ x j < c j ∧ f x ≠ f (move x i j))
  constructor
  · rintro ⟨a, _, bounds, sum, ne, pos, room, flip⟩
    have ha : Feasible c R a := ⟨bounds, sum⟩
    obtain ⟨hb, step⟩ := can_move ha ne pos room
    exact ⟨a, _, ha, hb, step, flip⟩
  · rintro ⟨a, b, ha, hb, step, flip⟩
    have := step.loss
    have := step.gain
    have := hb.1 j
    exact ⟨a, mem_box ha.1, ha.1, ha.2, step.distinct, by omega, by omega,
      by rw [move_eq step]; exact flip⟩

/-- All coordinates adjacent to `i`, without repetitions. -/
def neighbors (c : Row m) (R : Nat) (f : Row m → Bool) (i : Fin m) :=
  (List.finRange m).filter (fun j => decide (Edge c R f i j))

/-- Under positive capacities this is the equivalence class containing `i`. -/
def classOf (c : Row m) (R : Nat) (f : Row m → Bool) (i : Fin m) :=
  (List.finRange m).filter (fun j => !decide (Edge c R f i j))

def largestClassSize (c : Row m) (R : Nat) (f : Row m → Bool) : Nat :=
  ((List.finRange m).map (fun i => (classOf c R f i).length)).max?.getD 0

theorem mem_neighbors : j ∈ neighbors c R f i ↔ Edge c R f i j := by
  simp [neighbors]

theorem mem_classOf : j ∈ classOf c R f i ↔ ¬ Edge c R f i j := by
  simp [classOf]

theorem partition_size :
    (neighbors c R f i).length + (classOf c R f i).length = m := by
  simpa only [neighbors, classOf, List.length_append, List.length_finRange] using
    (List.filter_append_perm (fun j => decide (Edge c R f i j)) (List.finRange m)).length_eq

theorem neighbors_sufficient (pos : ∀ t, 0 < c t) (i : Fin m) :
    Sufficient c R f (neighbors c R f i) := by
  apply sufficient_iff_covers.mpr
  intro j k edge
  by_cases h : Edge c R f i j
  · exact .inl (mem_neighbors.mpr h)
  right
  apply mem_neighbors.mpr
  apply Decidable.byContradiction
  intro other
  exact nonedge_trans (pos i) (fun e => h e.symm) other edge

/-- Omitting a coordinate forces the plan to include all its neighbors. -/
theorem neighbors_subset (works : Sufficient c R f q) (miss : i ∉ q) :
    neighbors c R f i ⊆ q := by
  intro j hj
  exact ((sufficient_iff_covers.mp works) i j (mem_neighbors.mp hj)).resolve_left miss

theorem largest_class (hm : 0 < m) :
    ∃ i, (classOf c R f i).length = largestClassSize c R f ∧
      ∀ j, (classOf c R f j).length ≤ largestClassSize c R f := by
  unfold largestClassSize
  cases h : ((List.finRange m).map (fun i => (classOf c R f i).length)).max? with
  | none =>
    have := congrArg List.length (List.max?_eq_none_iff.mp h)
    simp at this
    omega
  | some n =>
    obtain ⟨attain, upper⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp attain
    exact ⟨i, hi, fun j => upper _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)⟩

/-- Length counts every question, including repeats. The optimum must be attained. -/
def Minimum (c : Row m) (R : Nat) (f : Row m → Bool) (n : Nat) : Prop :=
  (∀ q, Sufficient c R f q → n ≤ q.length) ∧
  (∃ q, Sufficient c R f q ∧ q.length = n)

/-- F equals the number of columns minus the largest nonedge class size. -/
theorem fixed_list_minimum (pos : ∀ t, 0 < c t) :
    Minimum c R f (m - largestClassSize c R f) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨fun _ _ => by omega, [], sufficient_iff_covers.mpr ?_, by simp⟩
    intro i
    exact Fin.elim0 i
  obtain ⟨i, hi, upper⟩ := largest_class (c := c) (R := R) (f := f) (by omega)
  constructor
  · intro q works
    by_cases skipped : ∃ j, j ∉ q
    · obtain ⟨j, hj⟩ := skipped
      have nd : (neighbors c R f j).Nodup := List.filter_sublist.nodup (List.nodup_finRange m)
      have := nd.length_le_of_subset (neighbors_subset works hj)
      have := partition_size (c := c) (R := R) (f := f) (i := j)
      have := upper j
      omega
    · have all : List.finRange m ⊆ q := by
        intro j _
        exact Decidable.byContradiction (fun h => skipped ⟨j, h⟩)
      have len := (List.nodup_finRange m).length_le_of_subset all
      rw [List.length_finRange] at len
      omega
  · refine ⟨neighbors c R f i, neighbors_sufficient pos i, ?_⟩
    have := partition_size (c := c) (R := R) (f := f) (i := i)
    omega

/-- With a zero middle capacity, the two missing edges need not imply the third. -/
theorem zero_capacity_example :
    let c : Row 3 := fun t => if t = 1 then 0 else 1
    let f : Row 3 → Bool := fun x => x 0 == 1
    ¬ Edge c 1 f 0 1 ∧ ¬ Edge c 1 f 1 2 ∧ Edge c 1 f 0 2 := by
  decide

#print axioms local_flip
#print axioms sufficient_iff_covers
#print axioms nonedge_equivalence
#print axioms fixed_list_minimum

end Transfers
