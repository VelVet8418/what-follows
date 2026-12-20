import BDeltaPlay

/-!
# Unasked columns in the timed strategy

The last two pool positions carry different roles even when other
replies have equal values. A question outside the pool costs one place
in the budget, including a repeated question.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {g : Schedule m} {P C Q D : List (Fin m)}
  {x : Row m} {φ : Timing} {f w i j a : Fin m}

private theorem split_two {V : List (Fin m)} {F : List Nat} {u v : Nat}
    (eq : V.map x = F ++ [u, v]) :
    ∃ D f w, V = D ++ [f, w] ∧ D.map x = F ∧ x f = u ∧ x w = v := by
  let D := V.take F.length
  let R := V.drop F.length
  have front : D.map x = F := by rw [List.map_take, eq, List.take_left]
  have tail : R.map x = [u, v] := by rw [List.map_drop, eq, List.drop_left]
  have len : R.length = 2 := by simpa using congrArg List.length tail
  obtain ⟨f, w, e⟩ : ∃ f w, R = [f, w] := by
    generalize R = S at len ⊢
    cases S with
    | nil => simp at len
    | cons f R =>
      cases R with
      | nil => simp at len
      | cons w R =>
        have zero : R = [] := by simpa using len
        exact ⟨f, w, by rw [zero]⟩
  have whole : D ++ R = V := List.take_append_drop _ _
  rw [e] at tail whole
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at tail
  exact ⟨D, f, w, whole.symm, front, tail⟩

private theorem hidden {V : List (Fin m)} (hist : g.History P C Q x)
    (split : P ++ C = D ++ V) (enough : V.length ≤ C.length) :
    ∀ y ∈ V, y ∉ P ++ Q := by
  have len := congrArg List.length split
  simp only [List.length_append] at len
  have sub : P ⊆ D := by
    have eq : P = D.take P.length := by
      have left := List.take_left (l₁ := P) (l₂ := C)
      rw [split, List.take_append_of_le_length (by omega : P.length ≤ D.length)] at left
      exact left.symm
    exact eq ▸ (List.take_sublist _ _).subset
  have loc := hist.loc
  rw [split] at loc
  have dis := (List.nodup_append.mp (loc.nodup_iff.mpr g.nd)).2.2
  intro y hy mem
  rcases List.mem_append.mp mem with yp | yq
  · exact dis y (sub yp) y hy rfl
  · exact hist.out y yq (loc.subset (List.mem_append_right D hy))

/-- D carries the ordinary replies. The high entry is at f and the
smaller reserved entry at w. Their assignment order need not be f,w. -/
structure Reserved (g : Schedule m) (P C Q : List (Fin m)) (x : Row m)
    (φ : Timing) (D : List (Fin m)) (f w : Fin m) : Prop where
  loc : (D ++ [f, w]).Perm g.pool
  vals : D.map x = g.front
  high : x f = g.high
  low : x w = g.low + φ.cost
  two : 2 ≤ C.length → f ∉ P ++ Q ∧ w ∉ P ++ Q ∧ φ.cost = 0
  one : C.length = 1 →
    (f ∉ P ++ Q ∧ g.pivot ∈ Q ∧ φ.cost = 0) ∨
    (w ∉ P ++ Q ∧ ((φ.cost = 0 ∧ g.pivot ∉ Q) ∨ φ.cost = 1))
  free : g.pivot ∉ Q → φ.cost = 0

theorem reserve (hist : g.History P C Q x) (valid : φ.legal g.pivot Q C.length)
    (vals : (P ++ C).map x = g.values φ) :
    ∃ D f w, Reserved g P C Q x φ D f w := by
  obtain ⟨u, v, last⟩ : ∃ u v, φ.last g.high g.low = [u, v] := by
    cases φ <;> exact ⟨_, _, rfl⟩
  unfold Schedule.values at vals
  rw [last] at vals
  obtain ⟨D, f, w, split, front, high, low⟩ := split_two vals
  have loc := hist.loc
  rw [split] at loc
  have both (enough : 2 ≤ C.length) : f ∉ P ++ Q ∧ w ∉ P ++ Q := by
    have free := hidden hist split enough
    exact ⟨free f (by simp), free w (by simp)⟩
  have final (one : C.length = 1) : w ∉ P ++ Q := by
    have lastEq : P ++ C = (D ++ [f]) ++ [w] := by simp [split]
    exact hidden hist lastEq (by simp [one]) w List.mem_cons_self
  cases φ with
  | plain =>
    change g.pivot ∉ Q ∨ C.length = 0 at valid
    simp only [Timing.last, List.cons.injEq, and_true] at last
    refine ⟨D, f, w, loc, front, high.trans last.1.symm, low.trans last.2.symm,
      fun e => ⟨(both e).1, (both e).2, rfl⟩, ?_, fun _ => rfl⟩
    intro one
    exact .inr ⟨final one, .inl ⟨rfl, valid.resolve_right (by omega)⟩⟩
  | early =>
    simp only [Timing.last, List.cons.injEq, and_true] at last
    have rev : (D ++ [w, f]).Perm g.pool :=
      ((List.Perm.swap f w []).append_left D).trans loc
    exact ⟨D, w, f, rev, front, low.trans last.2.symm, high.trans last.1.symm,
      fun e => ⟨(both e).2, (both e).1, rfl⟩,
      fun one => .inl ⟨final one, valid, rfl⟩, fun _ => rfl⟩
  | late =>
    change g.pivot ∈ Q ∧ C.length ≤ 1 at valid
    simp only [Timing.last, List.cons.injEq, and_true] at last
    exact ⟨D, f, w, loc, front, high.trans last.1.symm, low.trans last.2.symm,
      fun e => False.elim (by omega), fun one => .inr ⟨final one, .inr rfl⟩,
      fun h => False.elim (h valid.1)⟩

private theorem queried_two (ne : i ≠ j) (hi : i ∈ Q) (hj : j ∈ Q) : 2 ≤ Q.length :=
  (show [i, j].Nodup by simp [ne]).length_le_of_subset (by simp [hi, hj])

private theorem queried_three (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j)
    (ha : a ∈ Q) (hi : i ∈ Q) (hj : j ∈ Q) : 3 ≤ Q.length :=
  (show [a, i, j].Nodup by simp [ij, ai, aj]).length_le_of_subset (by simp [ha, hi, hj])

/-- Either lower a selected first-row entry, or add a unit to the
witness pair. In the latter case the unit comes from the pivot or from
the final hidden position whose reply was raised. -/
def Options (large : Prop) (seen : List (Fin m)) (a f w j pivot : Fin m)
    (φ : Timing) : Prop :=
  (f ∉ seen ∧ φ.cost = 0 ∧ (w ∉ seen ∨ j ∉ seen)) ∨
  (large ∧ a ∉ seen ∧ (w ∉ seen ∨ j ∉ seen)) ∨
  (j ∉ seen ∧ ((φ.cost = 0 ∧ pivot ∉ seen) ∨ (φ.cost = 1 ∧ w ∉ seen)))

theorem choices {large : Prop} (hist : g.History P C Q x)
    (endings : Reserved g P C Q x φ D f w) (first : j ∈ Q → i ∈ Q)
    (distinct : [a, g.pivot, i, j].Nodup)
    (fixed : large → a ∉ g.pool) (tail : g.pivot ∉ g.pool) (zero : j ∉ g.pool)
    (extra : Q.length ≤ C.length + 1) (small : ¬large → Q.length ≤ C.length) :
    Options large (P ++ Q) a f w j g.pivot φ := by
  simp at distinct
  have ij : i ≠ j := distinct.2.2
  have split (t) (outside : t ∉ g.pool) : t ∉ P ++ Q ↔ t ∉ Q := by
    have mp : t ∉ P := fun e => outside (hist.loc.subset (List.mem_append_left C e))
    simp [mp]
  have short (bound : Q.length ≤ 1) : j ∉ P ++ Q := by
    apply (split j zero).mpr
    intro h
    have := queried_two ij (first h) h
    omega
  have paid (t) (ht : t ∈ Q) (ti : t ≠ i) (tj : t ≠ j) (bound : Q.length ≤ 2) :
      j ∉ P ++ Q := by
    apply (split j zero).mpr
    intro h
    have := queried_three ij ti tj ht (first h) h
    omega
  by_cases many : 2 ≤ C.length
  · obtain ⟨mf, mw, cost⟩ := endings.two many
    exact .inl ⟨mf, cost, .inl mw⟩
  by_cases one : C.length = 1
  · rcases endings.one one with ⟨mf, hit, fee⟩ | ⟨mw, action⟩
    · have z := paid g.pivot hit distinct.2.1.1 distinct.2.1.2 (by omega)
      exact .inl ⟨mf, fee, .inr z⟩
    by_cases available : large ∧ a ∉ P ++ Q
    · exact .inr (.inl ⟨available.1, available.2, .inl mw⟩)
    have mj : j ∉ P ++ Q := by
      by_cases big : large
      · have hit : a ∈ Q := Decidable.byContradiction fun e =>
          available ⟨big, (split a (fixed big)).mpr e⟩
        exact paid a hit distinct.1.2.1 distinct.1.2.2 (by omega)
      · exact short (by have := small big; omega)
    refine .inr (.inr ⟨mj, ?_⟩)
    rcases action with ⟨cost, miss⟩ | cost
    · exact .inl ⟨cost, (split g.pivot tail).mpr miss⟩
    · exact .inr ⟨cost, mw⟩
  have mj := short (by omega)
  by_cases available : large ∧ a ∉ P ++ Q
  · exact .inr (.inl ⟨available.1, available.2, .inr mj⟩)
  have hiddenPivot : g.pivot ∉ Q := by
    intro hit
    by_cases big : large
    · have aq : a ∈ Q := Decidable.byContradiction fun e =>
        available ⟨big, (split a (fixed big)).mpr e⟩
      have := queried_two distinct.1.1 aq hit
      omega
    · have := small big
      have := List.length_pos_of_mem hit
      omega
  exact .inr (.inr ⟨mj, .inl ⟨endings.free hiddenPivot, (split g.pivot tail).mpr hiddenPivot⟩⟩)

#print axioms reserve
#print axioms choices

end Transfers.Batch.Delta
