import ScheduleTools

/-!
# A scheduling lemma for adaptive queries

A schedule names the coordinates still free to vary. Each fresh question
inside this set fixes one reply. A terminal pair admits two feasible rows
with opposite outputs, both agreeing with all replies so far. Repeats and
questions outside the free set may use up a question without reducing it.

An optional third row agrees with one terminal row throughout the original
variable set V. This forces one additional question so long as all questions
stay inside V. A first question outside V has already spent the extra step.
-/

namespace Transfers

variable {m : Nat} {c z r : Row m} {R d : Nat} {f : Row m → Bool}
variable {B V U H : List (Fin m)} {L P : List Nat} {bonus : Bool}

private def writeAt (r : Row m) (i : Fin m) (v : Nat) : Row m :=
  fun k => if k = i then v else r k

/-- The endpoints come from the peak inequalities. The rest of the plan
    only depends on the next coordinate, with all earlier replies preserved. -/
private inductive Plan (c : Row m) (R : Nat) (f : Row m → Bool)
    (V : List (Fin m)) (bonus : Bool) : List (Fin m) → Row m → Prop where
  | last {u v : Fin m} {r : Row m}
      (sub : [u, v] ⊆ V) (fork : Fork c R f V bonus r u v) :
      Plan c R f V bonus [u, v] r
  | step {U : List (Fin m)} {r : Row m} (sub : U ⊆ V) (nd : U.Nodup)
      (ne : U ≠ []) (answer : Fin m → Nat)
      (cont : ∀ i ∈ U, Plan c R f V bonus (U.erase i) (writeAt r i (answer i))) :
      Plan c R f V bonus U r

/-- Any plan also admits opposite completions before all replies are used. -/
private theorem Plan.opposite (p : Plan c R f V bonus U r) :
    ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
      ∀ k, k ∉ U → x k = r k ∧ y k = r k := by
  induction p with
  | last _ fork =>
    obtain ⟨x, y, hx, hy, diff, off, _⟩ := fork
    refine ⟨x, y, hx, hy, diff, ?_⟩
    intro k hk
    simp at hk
    exact off k hk.1 hk.2
  | @step U r _ _ ne _ _ ih =>
    obtain ⟨i, h⟩ : ∃ i, i ∈ U := by
      obtain ⟨i, t, e⟩ := List.exists_cons_of_ne_nil ne
      exact ⟨i, by simp [e]⟩
    obtain ⟨x, y, hx, hy, diff, off⟩ := ih i h
    refine ⟨x, y, hx, hy, diff, ?_⟩
    intro k hk
    have ki : k ≠ i := fun e => hk (e ▸ h)
    simpa [writeAt, ki] using off k (fun e => hk (List.mem_of_mem_erase e))

private def Runs (t : Tree m) (d : Nat) (f : Row m → Bool) (x : Row m) : Prop :=
  t.eval x = f x ∧ (t.path x).length ≤ d

private theorem Runs.next {i : Fin m} {branch : Nat → Tree m} {a : Nat} {x : Row m}
    (h : Runs (.ask i branch) d f x) (e : x i = a) :
    Runs (branch a) (d - 1) f x := by
  simp only [Runs, Tree.eval, Tree.path, e, List.length_cons] at h
  exact ⟨h.1, Nat.le_sub_of_add_le h.2⟩

private theorem needs_question {t : Tree m} {x y : Row m}
    (hx : Runs t d f x) (hy : Runs t d f y) (ne : f x ≠ f y) : 1 ≤ d := by
  cases t with
  | leaf b => exact False.elim (ne (hx.1.symm.trans hy.1))
  | ask i branch =>
    have h := hx.2
    rw [Tree.path, List.length_cons] at h
    omega

/-- A live extra question allows the terminal witness to vary anywhere
    outside V. With no extra question we require equality off all free places. -/
private def Respect (V U : List (Fin m)) (live : Bool) (r x : Row m) : Prop :=
  ∀ k, k ∉ U → (live = true → k ∈ V) → x k = r k

private theorem Plan.bound (t : Tree m) (p : Plan c R f V bonus U r) (live : Bool)
    (allowed : live = true → bonus = true)
    (good : ∀ x, Feasible c R x → Respect V U live r x → Runs t d f x) :
    U.length + live.toNat ≤ d + 1 := by
  induction t generalizing U r d live with
  | leaf b =>
    obtain ⟨x, y, hx, hy, ne, off⟩ := p.opposite
    have gx := good x hx fun k hk _ => (off k hk).1
    have gy := good y hy fun k hk _ => (off k hk).2
    exact False.elim (ne (gx.1.symm.trans gy.1))
  | ask i branch ih =>
    have positive : 1 ≤ d := by
      obtain ⟨x, y, hx, hy, ne, off⟩ := p.opposite
      exact needs_question (good x hx fun k hk _ => (off k hk).1)
        (good y hy fun k hk _ => (off k hk).2) ne
    by_cases inside : i ∈ U
    · cases p with
      | @last u v r sub fork =>
        cases live with
        | false => simp; omega
        | true =>
          obtain ⟨x, y, hx, hy, ne, off, extra⟩ := fork
          obtain ⟨w, hw, diff, same⟩ := extra (allowed rfl)
          have ry : Respect V [u, v] true r y := by
            intro k hk _
            simp at hk
            exact (off k hk.1 hk.2).2
          have rw' : Respect V [u, v] true r w := by
            intro k hk hv
            exact (same k (hv rfl)).trans (ry k hk hv)
          have gw := (good w hw rw').next (same i (sub inside))
          have gy := (good y hy ry).next (a := y i) rfl
          have need := needs_question gw gy diff
          simp
          omega
      | @step U r sub nd _ answer cont =>
        have advance : ∀ x, Feasible c R x →
            Respect V (U.erase i) live (writeAt r i (answer i)) x →
            Runs (branch (answer i)) (d - 1) f x := by
          intro x hx h
          have eq : x i = answer i := by
            simpa [writeAt] using h i nd.not_mem_erase (fun _ => sub inside)
          apply (good x hx ?_).next eq
          intro k hk hv
          have ki : k ≠ i := fun e => hk (e ▸ inside)
          simpa [writeAt, ki] using h k (fun e => hk (List.mem_of_mem_erase e)) hv
        have bound := ih (answer i) (cont i inside) live allowed advance
        rw [List.length_erase_of_mem inside] at bound
        omega
    · -- A repeated or external question consumes one step without a fresh reply.
      have advance : ∀ x, Feasible c R x → Respect V U false r x →
          Runs (branch (r i)) (d - 1) f x := by
        intro x hx h
        have fixed (k) (hk : k ∉ U) := h k hk (by simp)
        exact (good x hx fun k hk _ => fixed k hk).next (fixed i inside)
      have bound := ih (r i) p false (by simp) advance
      have := Bool.toNat_le live
      omega

private theorem run_plan (ok : AdaptiveAtMost c R f d) (p : Plan c R f V bonus V z) :
    V.length + bonus.toNat ≤ d + 1 := by
  obtain ⟨t, solves, depth⟩ := ok
  apply p.bound t bonus id
  intro x hx _
  exact ⟨solves x hx, depth x hx⟩


/-! ## Scheduling replies on one set -/

private theorem unaltered_map {i : Fin m} (miss : i ∉ H) (r : Row m) (a : Nat) :
    H.map (writeAt r i a) = H.map r := by
  apply List.map_congr_left
  intro k hk
  have ne : k ≠ i := fun e => miss (e ▸ hk)
  simp [writeAt, ne]

/-- Moving a fresh coordinate from U to H preserves the multiset of locations.
    The updated row records the new answer in H without changing prior answers. -/
private theorem record {i : Fin m} (nd : B.Nodup) (loc : (U ++ H).Perm B)
    (off : ∀ k, k ∉ B → r k = z k) (hi : i ∈ U) (a : Nat) :
    (U.erase i ++ i :: H).Perm B ∧
    (i :: H).map (writeAt r i a) = a :: H.map r ∧
    ∀ k, k ∉ B → writeAt r i a k = z k := by
  have hiB : i ∈ B := loc.subset (List.mem_append.mpr (.inl hi))
  have hiH : i ∉ H := by
    intro h
    exact (List.nodup_append.mp (loc.symm.nodup nd)).2.2 i hi i h rfl
  refine ⟨?_, ?_, ?_⟩
  · exact List.perm_middle.trans (((List.perm_cons_erase hi).symm.append_right H).trans loc)
  · rw [List.map_cons, unaltered_map hiH]
    simp [writeAt]
  · intro k hk
    have ne : k ≠ i := fun e => hk (e ▸ hiB)
    simp [writeAt, ne, off k hk]

private theorem pair_plan (sub : B ⊆ V) (nd : B.Nodup) (len : B.length = L.length + 2)
    (finish : ∀ (u v : Fin m) (H : List (Fin m)), (u :: v :: H).Perm B →
      ∀ r : Row m, (H.map r).Perm L → (∀ k, k ∉ B → r k = z k) →
      Fork c R f V bonus r u v)
    (loc : (U ++ H).Perm B) (vals : (P ++ H.map r).Perm L)
    (off : ∀ k, k ∉ B → r k = z k) :
    Plan c R f V bonus U r := by
  induction P generalizing U H r with
  | nil =>
    have size := loc.length_eq
    have count := vals.length_eq
    simp at size count
    have two : U.length = 2 := by omega
    obtain ⟨u, W, eq⟩ := List.exists_cons_of_ne_nil
      (show U ≠ [] by intro e; rw [e] at two; contradiction)
    subst U
    rw [List.length_cons] at two
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (show W.length = 1 by omega)
    exact .last (((List.subset_append_left _ H).trans loc.subset).trans sub)
      (finish u v H loc r vals off)
  | cons a P ih =>
    have size := loc.length_eq
    have count := vals.length_eq
    simp at size count
    have un : U ≠ [] := by intro e; simp [e] at size; omega
    refine .step (((List.subset_append_left _ H).trans loc.subset).trans sub)
      (List.nodup_append.mp (loc.symm.nodup nd)).1 un (fun _ => a) ?_
    intro i hi
    obtain ⟨loc', eq, off'⟩ := record nd loc off hi a
    apply ih loc' _ off'
    rw [eq]
    exact List.perm_middle.trans vals

/-- With no distinguished column, assign one unused value on each fresh
    question until only two places remain. -/
theorem schedule_pair (ok : AdaptiveAtMost c R f d) (nd : B.Nodup)
    (len : B.length = L.length + 2)
    (finish : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → (∀ k, k ∉ B → r k = z k) →
      Fork c R f B false r u v) : B.length ≤ d + 1 := by
  have p := pair_plan (U := B) (H := []) (P := L) (r := z)
    (.refl B) nd len finish (by simp) (by simp) (fun _ _ => rfl)
  simpa using run_plan ok p


/-! ## One distinguished coordinate -/

private theorem flip_places {u v : Fin m} (h : Fork c R f V bonus r u v) :
    Fork c R f V bonus r v u := by
  obtain ⟨x, y, hx, hy, diff, off, extra⟩ := h
  exact ⟨x, y, hx, hy, diff, fun k hv hu => off k hu hv, extra⟩

variable {j : Fin m} {a reply : Nat}

/-- If the marked place has been asked, freeze its value and use the ordinary
    schedule. If it is still hidden, the last ordinary reply is a. -/
private theorem marked_plan (nd : B.Nodup) (miss : j ∉ B)
    (len : B.length = L.length + 2)
    (skip : ∀ (u : Fin m) (U : List (Fin m)), (u :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm (L ++ [a]) → (∀ k, k ∉ B → r k = z k) →
      Fork c R f (j :: B) bonus r u j)
    (seen : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → r j = reply →
      (∀ k, k ∉ j :: B → r k = z k) → Fork c R f (j :: B) bonus r u v)
    (loc : (U ++ H).Perm B) (vals : (P ++ H.map r).Perm L)
    (off : ∀ k, k ∉ B → r k = z k) {n : Nat} (hl : P.length ≤ n) :
    Plan c R f (j :: B) bonus (j :: U) r := by
  induction n using Nat.strongRecOn generalizing U H r P
  rename_i n ih
  have subU := (List.subset_append_left U H).trans loc.subset
  have subH := (List.subset_append_right U H).trans loc.subset
  have sub : j :: U ⊆ j :: B := by
    intro k hk
    rcases List.mem_cons.mp hk with e | h
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (subU h))
  have ndU := (List.nodup_append.mp (loc.symm.nodup nd)).1
  have nd' : (j :: U).Nodup := List.nodup_cons.mpr ⟨fun h => miss (subU h), ndU⟩
  refine .step sub nd' (by simp) (fun i => if i = j then reply else P.headD a) ?_
  intro i hi
  by_cases e : i = j
  · subst i
    rw [List.erase_cons_head, ite_eq_left rfl]
    have finish : ∀ (u v : Fin m) (K : List (Fin m)), (u :: v :: K).Perm B →
        ∀ s : Row m, (K.map s).Perm L → (∀ k, k ∉ B → s k = writeAt z j reply k) →
        Fork c R f (j :: B) bonus s u v := by
      intro u v K perm s hperm ho
      apply seen u v K perm s hperm
      · simpa [writeAt] using ho j miss
      · intro k hk
        simp at hk
        simpa [writeAt, hk.1] using ho k hk.2
    apply pair_plan (P := P) (List.subset_cons_of_subset j (.refl B)) nd len
      finish loc
    · rw [unaltered_map (show j ∉ H from fun h => miss (subH h))]
      exact vals
    · intro k hk
      simp [writeAt, off k hk]
  · have h : i ∈ U := (List.mem_cons.mp hi).resolve_left e
    rw [List.erase_cons_tail (by simp [Ne.symm e]), ite_eq_right e]
    obtain ⟨loc', eq, off'⟩ := record nd loc off h (P.headD a)
    cases P with
    | nil =>
      have size := loc'.length_eq
      have count := vals.length_eq
      simp at size count
      obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp
        (show (U.erase i).length = 1 by omega)
      rw [hu] at loc' ⊢
      have huB : u ∈ B := loc'.subset (by simp)
      refine .last ?_ (flip_places (skip u (i :: H) loc' _ ?_ off'))
      · intro k hk
        simp at hk
        rcases hk with rfl | rfl <;> simp [huB]
      · rw [eq]
        have hv : (H.map r).Perm L := vals
        exact (hv.cons a).trans (List.perm_append_comm (l₁ := [a]) (l₂ := L))
    | cons b P =>
      have less : P.length < n := by simp at hl; omega
      apply ih P.length less loc' (P := P) _ off' (Nat.le_refl _)
      rw [eq]
      exact List.perm_middle.trans vals

/-- The distinguished coordinate j may be asked at any time. If it is left
    to the end, the other free coordinate partners it. If j was asked, the
    reserved value a remains unused and two ordinary places are still free. -/
theorem schedule_marked (ok : AdaptiveAtMost c R f d) (nd : B.Nodup) (miss : j ∉ B)
    (len : B.length = L.length + 2)
    (skip : ∀ (u : Fin m) (U : List (Fin m)), (u :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm (L ++ [a]) → (∀ k, k ∉ B → r k = z k) →
      Fork c R f (j :: B) bonus r u j)
    (seen : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → r j = reply →
      (∀ k, k ∉ j :: B → r k = z k) → Fork c R f (j :: B) bonus r u v) :
    B.length + bonus.toNat ≤ d := by
  have p := marked_plan (U := B) (H := []) (P := L) (r := z)
    nd miss len skip seen (by simp) (by simp) (fun _ _ => rfl) (Nat.le_refl _)
  have h := run_plan ok p
  rw [List.length_cons] at h
  omega

#print axioms schedule_pair
#print axioms schedule_marked

end Transfers
