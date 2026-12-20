import BatchFrame

/-!
# A timed ordered-list strategy

There is one distinguished tail position, called the pivot. All other
tail answers are independent of the order of questions. The first
question at the pivot can change the last two pool entries if neither
has been seen. If exactly one has been seen, it changes only the final
entry and pays for the increase by reducing the pivot by one.

The two witness columns form a separate pair. On the first question in
the pair, the queried member receives the specified mass. The other
member has value zero. The strategy permits repeated questions.
-/

namespace Transfers.Batch.Delta

inductive Timing where
  | plain
  | early
  | late

def Timing.last (T q : Nat) : Timing → List Nat
  | .plain => [T, q]
  | .early => [q, T]
  | .late => [T, q + 1]

def Timing.cost : Timing → Nat
  | .late => 1
  | _ => 0

variable {m : Nat}

/-- Once the pool is exhausted, querying the pivot no longer causes an
adjustment. The plain schedule can then persist even if the pivot is known. -/
def Timing.legal (pivot : Fin m) (Q : List (Fin m)) (left : Nat) : Timing → Prop
  | .plain => pivot ∉ Q ∨ left = 0
  | .early => pivot ∈ Q
  | .late => pivot ∈ Q ∧ left ≤ 1

structure Schedule (m : Nat) where
  pool : List (Fin m)
  front : List Nat
  high : Nat
  low : Nat
  pivot : Fin m
  b : Fin m
  h : Fin m
  mass : Nat
  base : Row m
  nd : pool.Nodup
  len : pool.length = front.length + 2

namespace Schedule

variable {g : Schedule m} {φ : Timing} {i j u : Fin m}
  {P C Q : List (Fin m)} {r : Row m} {a n : Nat}

def values (g : Schedule m) (φ : Timing) := g.front ++ φ.last g.high g.low

def outside (g : Schedule m) (φ : Timing) (i j : Fin m) : Row m := fun k =>
  if k = i then g.mass else if k = j then 0 else
  if k = g.pivot then g.base k - φ.cost else g.base k

/-- P lists the distinct pool questions in order. C is an ordering of
the remaining pool positions. Q lists questions outside the pool. The
row r completes the prescribed replies, including all hidden positions. -/
structure History (g : Schedule m) (P C Q : List (Fin m)) (r : Row m) : Prop where
  loc : (P ++ C).Perm g.pool
  out : ∀ k ∈ Q, k ∉ g.pool
  plan : ∃ φ i j, φ.legal g.pivot Q C.length ∧ SamePair g.b g.h i j ∧
    (j ∈ Q → i ∈ Q) ∧ (P ++ C).map r = g.values φ ∧
    ∀ k, k ∉ g.pool → r k = g.outside φ i j k

private theorem legal_shrink (h : φ.legal g.pivot Q n) (small : a ≤ n) :
    φ.legal g.pivot Q a := by
  cases φ with
  | plain =>
    change g.pivot ∉ Q ∨ n = 0 at h
    exact h.imp_right fun eq => by omega
  | early => exact h
  | late =>
    change g.pivot ∈ Q ∧ n ≤ 1 at h
    exact ⟨h.1, Nat.le_trans small h.2⟩

/-- An external question changes neither the prefix of pool values
already used nor the answer to any earlier question at the pivot. -/
private theorem change_time (u : Fin m) (size : a + n = g.front.length + 2)
    (valid : φ.legal g.pivot Q n) :
    ∃ ψ : Timing, ψ.legal g.pivot (u :: Q) n ∧
      (g.values φ).take a = (g.values ψ).take a ∧
      (g.pivot ∈ Q → φ.cost = ψ.cost) := by
  cases φ with
  | early => exact ⟨.early, List.mem_cons_of_mem u valid, rfl, fun _ => rfl⟩
  | late =>
    change g.pivot ∈ Q ∧ n ≤ 1 at valid
    exact ⟨.late, ⟨List.mem_cons_of_mem u valid.1, valid.2⟩, rfl, fun _ => rfl⟩
  | plain =>
    change g.pivot ∉ Q ∨ n = 0 at valid
    by_cases keep : g.pivot ∉ u :: Q ∨ n = 0
    · exact ⟨.plain, keep, rfl, fun _ => rfl⟩
    have seen : g.pivot ∈ u :: Q := Decidable.byContradiction fun no => keep (.inl no)
    have remains : n ≠ 0 := fun e => keep (.inr e)
    by_cases enough : 2 ≤ n
    · refine ⟨.early, seen, ?_, fun _ => rfl⟩
      have le : a ≤ g.front.length := by omega
      unfold values
      rw [List.take_append_of_le_length le, List.take_append_of_le_length le]
    have fresh := valid.resolve_right remains
    refine ⟨.late, ⟨seen, by omega⟩, ?_, fun h => False.elim (fresh h)⟩
    have len : a = (g.front ++ [g.high]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    have take (x : Nat) : (g.front ++ [g.high, x]).take a = g.front ++ [g.high] := by
      rw [len]
      simpa only [List.append_assoc, List.singleton_append] using
        (List.take_left (l₁ := g.front ++ [g.high]) (l₂ := [x]))
    exact (take g.low).trans (take (g.low + 1)).symm

/-- If this is the first question about the pair, either orientation
is still possible. Select the queried place for the mass. -/
private theorem change_pair (u : Fin m) (pair : SamePair g.b g.h i j)
    (first : j ∈ Q → i ∈ Q) :
    ∃ i' j', SamePair g.b g.h i' j' ∧ (j' ∈ u :: Q → i' ∈ u :: Q) ∧
      ∀ t ∈ Q, (t = i ↔ t = i') ∧ (t = j ↔ t = j') := by
  by_cases keep : j ∈ u :: Q → i ∈ u :: Q
  · exact ⟨i, j, pair, keep, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have absent : i ∉ u :: Q := fun hi => keep (fun _ => hi)
  have mi : i ∉ Q := fun hi => absent (List.mem_cons_of_mem _ hi)
  have mj : j ∉ Q := fun hj => mi (first hj)
  refine ⟨j, i, pair.swap, fun hi => False.elim (absent hi), ?_⟩
  intro t ht
  have ti : t ≠ i := fun e => mi (e ▸ ht)
  have tj : t ≠ j := fun e => mj (e ▸ ht)
  simp [ti, tj]

private theorem assign_list (D : List (Fin m)) (V : List Nat)
    (nd : D.Nodup) (len : D.length = V.length) (z : Row m) :
    ∃ r : Row m, D.map r = V ∧ ∀ k, k ∉ D → r k = z k := by
  induction D generalizing V with
  | nil =>
    have e : V = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨z, e.symm, fun _ _ => rfl⟩
  | cons k D ih =>
    obtain ⟨v, V, rfl⟩ := List.exists_cons_of_ne_nil
      (show V ≠ [] by intro e; simp [e] at len)
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨r, vals, off⟩ := ih V nd' (by simpa using len)
    refine ⟨answerAt r k v, ?_, ?_⟩
    · have eq : D.map (answerAt r k v) = D.map r := by
        apply List.map_congr_left
        intro x hx
        have ne : x ≠ k := fun e => fresh (e ▸ hx)
        simp [answerAt, ne]
      rw [List.map_cons, eq, vals]
      simp [answerAt]
    · intro x hx
      rw [List.mem_cons, not_or] at hx
      simp [answerAt, hx.1, off x hx.2]

private theorem assign (loc : (P ++ C).Perm g.pool) (φ : Timing) (i j : Fin m) :
    ∃ r : Row m, (P ++ C).map r = g.values φ ∧
      ∀ k, k ∉ g.pool → r k = g.outside φ i j k := by
  have size : (P ++ C).length = (g.values φ).length := by
    rw [loc.length_eq, g.len]
    cases φ <;> simp [values, Timing.last]
  obtain ⟨r, vals, off⟩ := assign_list _ _ (loc.nodup_iff.mpr g.nd) size (g.outside φ i j)
  exact ⟨r, vals, fun k hk => off k (fun h => hk (loc.subset h))⟩

private theorem initial (g : Schedule m) : ∃ r, g.History [] g.pool [] r := by
  have loc : ([] ++ g.pool).Perm g.pool := .refl _
  obtain ⟨r, vals, off⟩ := assign loc .plain g.b g.h
  exact ⟨r, loc, by simp, .plain, g.b, g.h, .inl (by simp),
    .inl ⟨rfl, rfl⟩, by simp, vals, off⟩

private theorem past {C' : List (Fin m)} {r' : Row m} {ψ : Timing}
    (before : (P ++ C).map r = g.values φ)
    (after : (P ++ C').map r' = g.values ψ)
    (eq : (g.values φ).take P.length = (g.values ψ).take P.length) : Agree P r r' := by
  rw [← before, ← after, ← List.map_take, ← List.map_take, List.take_left, List.take_left] at eq
  exact List.map_eq_map_iff.mp eq

/-- A fresh internal question can take the next position in the pool.
An external question may reorient the witness pair or change the timing.
Repeats keep the observed value. -/
private theorem extend_history (hist : g.History P C Q r) (u : Fin m) :
    ∃ P' C' Q' r', g.History P' C' Q' r' ∧
      P'.length + Q'.length ≤ P.length + Q.length + 1 ∧
      u ∈ P' ++ Q' ∧ P ++ Q ⊆ P' ++ Q' ∧ Agree (P ++ Q) r r' := by
  obtain ⟨φ, i, j, valid, pair, first, vals, off⟩ := hist.plan
  by_cases fresh : u ∈ C
  · have loc : ((P ++ [u]) ++ C.erase u).Perm g.pool := by
      rw [List.append_assoc]
      exact ((List.perm_cons_erase fresh).symm.append_left P).trans hist.loc
    obtain ⟨r', vals', off'⟩ := assign loc φ i j
    have allowed := legal_shrink (a := (C.erase u).length) valid
      (by rw [List.length_erase_of_mem fresh]; omega)
    have same : Agree P r r' := by
      rw [List.append_assoc] at vals'
      exact past vals vals' rfl
    refine ⟨P ++ [u], C.erase u, Q, r', ⟨loc, hist.out, φ, i, j, allowed, pair, first,
      vals', off'⟩, ?_, by simp, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro t ht
      rcases List.mem_append.mp ht with hp | hq
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hq
    · intro t ht
      rcases List.mem_append.mp ht with hp | hq
      · exact same t hp
      · exact (off t (hist.out t hq)).trans (off' t (hist.out t hq)).symm
  by_cases inside : u ∈ g.pool
  · have known : u ∈ P := (List.mem_append.mp (hist.loc.mem_iff.mpr inside)).resolve_right fresh
    exact ⟨P, C, Q, r, hist, by omega, List.mem_append_left _ known,
      fun {_} h => h, fun _ _ => rfl⟩
  have size := hist.loc.length_eq.trans g.len
  rw [List.length_append] at size
  obtain ⟨ψ, legal, prefixEq, fee⟩ := change_time u size valid
  obtain ⟨i', j', pair', first', both⟩ := change_pair u pair first
  obtain ⟨r', vals', off'⟩ := assign hist.loc ψ i' j'
  have ext : ∀ t ∈ u :: Q, t ∉ g.pool := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact inside
    · exact hist.out t h
  refine ⟨P, C, u :: Q, r', ⟨hist.loc, ext, ψ, i', j', legal, pair', first',
    vals', off'⟩, by rw [List.length_cons]; omega, by simp, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with hp | hq
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  · intro t ht
    rcases List.mem_append.mp ht with hp | hq
    · exact past vals vals' prefixEq t hp
    · have notPool := hist.out t hq
      obtain ⟨ti, tj⟩ := both t hq
      rw [off t notPool, off' t notPool]
      by_cases atPivot : t = g.pivot
      · have paid := fee (atPivot ▸ hq)
        simp only [outside, ti, tj, paid]
      · simp only [outside, ti, tj, atPivot, ite_false]

variable {c : Row m} {R d : Nat} {f : Row m → Bool}

/-- The completed reply row itself is feasible. A second feasible row
must give the other decision without changing any observed value. -/
def Ambiguous (g : Schedule m) (c : Row m) (R d : Nat) (f : Row m → Bool) : Prop :=
  ∀ P C Q r, g.History P C Q r → P.length + Q.length ≤ d →
    Feasible c R r ∧ ∃ x, Feasible c R x ∧ f r ≠ f x ∧ Agree (P ++ Q) r x

private theorem cannot_run (amb : g.Ambiguous c R d f) (tree : Tree m)
    (hist : g.History P C Q r) (budget : P.length + Q.length + n ≤ d)
    (good : ∀ x, Feasible c R x → Agree (P ++ Q) r x → Runs tree n f x) : False := by
  induction tree generalizing P C Q r n with
  | leaf b =>
    obtain ⟨hr, x, hx, flip, agree⟩ := amb P C Q r hist (by omega)
    exact flip ((good r hr (fun _ _ => rfl)).1.symm.trans (good x hx agree).1)
  | ask u branch ih =>
    have hr := (amb P C Q r hist (by omega)).1
    have positive := (good r hr (fun _ _ => rfl)).positive
    obtain ⟨P', C', Q', r', hist', size, mem, sub, same⟩ := extend_history hist u
    apply ih (r' u) (n := n - 1) hist' (by omega)
    intro x hx agree
    have old : Agree (P ++ Q) r x :=
      fun t ht => (same t ht).trans (agree t (sub ht))
    exact (good x hx old).next (agree u mem).symm

theorem obstruction (ok : AdaptiveAtMost c R f d) (amb : g.Ambiguous c R d f) : False := by
  obtain ⟨tree, solves, depth⟩ := ok
  obtain ⟨r, hist⟩ := initial g
  apply cannot_run amb tree (n := d) hist (by simp)
  exact fun x hx _ => ⟨solves x hx, depth x hx⟩

#print axioms obstruction

end Schedule
end Transfers.Batch.Delta
