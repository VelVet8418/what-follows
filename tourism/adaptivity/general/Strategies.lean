import PlayDefs

/-!
# Ordinary and marked blocks of questions

A reply list fixes one coordinate on each fresh question. One distinguished
coordinate may have its own reply. In either case a reserve of n further
questions is valid if observing all the variable positions still leaves an
opposite completion after any fewer than n other observations.
-/

namespace Transfers

variable {m : Nat} {c z r : Row m} {R d extra : Nat} {f : Row m → Bool}
variable {B V U H : List (Fin m)} {L P : List Nat}
variable {G : Row m → Row m → Prop}

private theorem unaltered_map {i : Fin m} (miss : i ∉ H) (r : Row m) (a : Nat) :
    H.map (answerAt r i a) = H.map r := by
  apply List.map_congr_left
  intro k hk
  have ne : k ≠ i := fun e => miss (e ▸ hk)
  simp [answerAt, ne]

/-- Moving a fresh coordinate from U to H preserves the multiset of locations.
    The updated row records the new answer without changing earlier answers. -/
private theorem record {i : Fin m} (nd : B.Nodup) (loc : (U ++ H).Perm B)
    (off : ∀ k, k ∉ B → r k = z k) (hi : i ∈ U) (a : Nat) :
    (U.erase i ++ i :: H).Perm B ∧
    (i :: H).map (answerAt r i a) = a :: H.map r ∧
    ∀ k, k ∉ B → answerAt r i a k = z k := by
  have hiB : i ∈ B := loc.subset (List.mem_append.mpr (.inl hi))
  have hiH : i ∉ H := by
    intro h
    exact (List.nodup_append.mp (loc.symm.nodup nd)).2.2 i hi i h rfl
  refine ⟨?_, ?_, ?_⟩
  · exact List.perm_middle.trans (((List.perm_cons_erase hi).symm.append_right H).trans loc)
  · rw [List.map_cons, unaltered_map hiH]
    simp [answerAt]
  · intro k hk
    have ne : k ≠ i := fun e => hk (e ▸ hiB)
    simp [answerAt, ne, off k hk]

private theorem pair_play (nd : B.Nodup) (len : B.length = L.length + 2)
    (finish : ∀ (u v : Fin m) (H : List (Fin m)), (u :: v :: H).Perm B →
      ∀ r : Row m, (H.map r).Perm L → (∀ k, k ∉ B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k)
    (loc : (U ++ H).Perm B) (vals : (P ++ H.map r).Perm L)
    (off : ∀ k, k ∉ B → r k = z k) : Plays U r G := by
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
    exact .last (finish u v H loc r vals off)
  | cons a P ih =>
    have size := loc.length_eq
    have count := vals.length_eq
    simp at size count
    have un : U ≠ [] := by intro e; simp [e] at size; omega
    refine .step (List.nodup_append.mp (loc.symm.nodup nd)).1 un (fun _ => a) ?_
    intro i hi
    obtain ⟨loc', eq, off'⟩ := record nd loc off hi a
    apply ih loc' _ off'
    rw [eq]
    exact List.perm_middle.trans vals

/-- With no distinguished coordinate, assign one unused value on each fresh
    question until only two places remain. -/
theorem play_pair (nd : B.Nodup) (len : B.length = L.length + 2)
    (finish : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → (∀ k, k ∉ B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k) :
    Plays B z G :=
  pair_play (U := B) (H := []) (P := L) (r := z)
    nd len finish (by simp) (by simp) (fun _ _ => rfl)

variable {j : Fin m} {a reply : Nat}

/-- When the marked place is asked, freeze its value and use the ordinary
    play. Otherwise, a is reserved as the last ordinary reply. -/
private theorem marked_play (nd : B.Nodup) (miss : j ∉ B)
    (len : B.length = L.length + 2)
    (skip : ∀ (u : Fin m) (U : List (Fin m)), (u :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm (L ++ [a]) → (∀ k, k ∉ B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ j → x k = r k ∧ y k = r k)
    (seen : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → r j = reply →
      (∀ k, k ∉ j :: B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k)
    (loc : (U ++ H).Perm B) (vals : (P ++ H.map r).Perm L)
    (off : ∀ k, k ∉ B → r k = z k) {n : Nat} (hl : P.length ≤ n) :
    Plays (j :: U) r G := by
  induction n using Nat.strongRecOn generalizing U H r P
  rename_i n ih
  have subU := (List.subset_append_left U H).trans loc.subset
  have subH := (List.subset_append_right U H).trans loc.subset
  have ndU := (List.nodup_append.mp (loc.symm.nodup nd)).1
  have nd' : (j :: U).Nodup := List.nodup_cons.mpr ⟨fun h => miss (subU h), ndU⟩
  refine .step nd' (by simp) (fun i => if i = j then reply else P.headD a) ?_
  intro i hi
  by_cases e : i = j
  · subst i
    rw [List.erase_cons_head, ite_eq_left rfl]
    have finish : ∀ (u v : Fin m) (K : List (Fin m)), (u :: v :: K).Perm B →
        ∀ s : Row m, (K.map s).Perm L → (∀ k, k ∉ B → s k = answerAt z j reply k) →
        ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ v → x k = s k ∧ y k = s k := by
      intro u v K perm s hperm ho
      apply seen u v K perm s hperm
      · simpa [answerAt] using ho j miss
      · intro k hk
        simp at hk
        simpa [answerAt, hk.1] using ho k hk.2
    apply pair_play (P := P) nd len finish loc
    · rw [unaltered_map (show j ∉ H from fun h => miss (subH h))]
      exact vals
    · intro k hk
      simp [answerAt, off k hk]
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
      have hv : (H.map r).Perm L := vals
      have hvals : ((i :: H).map (answerAt r i ([].headD a))).Perm (L ++ [a]) := by
        rw [eq]
        exact (hv.cons a).trans (List.perm_append_comm (l₁ := [a]) (l₂ := L))
      obtain ⟨x, y, hp, agree⟩ := skip u (i :: H) loc' _ hvals off'
      exact .last ⟨x, y, hp, fun k kj ku => agree k ku kj⟩
    | cons b P =>
      have less : P.length < n := by simp at hl; omega
      apply ih P.length less loc' (P := P) _ off' (Nat.le_refl _)
      rw [eq]
      exact List.perm_middle.trans vals

theorem play_marked (nd : B.Nodup) (miss : j ∉ B) (len : B.length = L.length + 2)
    (skip : ∀ (u : Fin m) (U : List (Fin m)), (u :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm (L ++ [a]) → (∀ k, k ∉ B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ j → x k = r k ∧ y k = r k)
    (seen : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → r j = reply →
      (∀ k, k ∉ j :: B → r k = z k) →
      ∃ x y, G x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k) :
    Plays (j :: B) z G :=
  marked_play (U := B) (H := []) (P := L) (r := z)
    nd miss len skip seen (by simp) (by simp) (fun _ _ => rfl) (Nat.le_refl _)

/-! ## Charging additional observations -/

def Reserve (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (extra : Nat) (x y : Row m) : Prop :=
  Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    (∀ Q : List (Fin m), Q.length < extra →
      ∃ w, Feasible c R w ∧ f w ≠ f y ∧ Agree V w y ∧ Agree Q w y)

private theorem endpoint {u v : Fin m} (h : ForkN c R f V extra r u v) :
    ∃ x y, Reserve c R f V extra x y ∧ ∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k := by
  obtain ⟨x, y, hx, hy, ne, off, further⟩ := h
  exact ⟨x, y, ⟨hx, hy, ne, further⟩, off⟩

private theorem same_path_answer (t : Tree m) (x y : Row m)
    (h : Agree (t.path x) y x) : t.eval y = t.eval x := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    rw [Tree.path] at h
    rw [Tree.eval, Tree.eval, h i List.mem_cons_self]
    exact ih _ (fun k hk => h k (List.mem_cons_of_mem i hk))

/-- U is still free inside V. The list Q records every question which did
    not use a fresh coordinate of U, including repeated questions. -/
private def Respect (V U Q : List (Fin m)) (r x : Row m) : Prop :=
  ∀ k, k ∉ U → k ∈ V ∨ k ∈ Q → x k = r k

private theorem reserve_bound (t : Tree m) (p : Plays U r (Reserve c R f V extra))
    (sub : U ⊆ V) (Q : List (Fin m))
    (good : ∀ x, Feasible c R x → Respect V U Q r x → Runs t d f x) :
    U.length + extra ≤ d + Q.length + 1 := by
  induction t generalizing U r d Q with
  | leaf b =>
    obtain ⟨x, y, ⟨hx, hy, ne, _⟩, off⟩ := p.completions
    have gx := good x hx fun k hk _ => (off k hk).1
    have gy := good y hy fun k hk _ => (off k hk).2
    exact False.elim (ne (gx.1.symm.trans gy.1))
  | ask i branch ih =>
    have positive : 1 ≤ d := by
      obtain ⟨x, _, ⟨hx, _⟩, off⟩ := p.completions
      exact (good x hx fun k hk _ => (off k hk).1).positive
    by_cases inside : i ∈ U
    · cases p with
      | @last u v r _ finish =>
        obtain ⟨x, y, ⟨_, hy, _, further⟩, off⟩ := finish
        have ry : Respect V [u, v] Q r y := by
          intro k hk _
          simp at hk
          exact (off k hk.1 hk.2).2
        have gy := (good y hy ry).next (a := y i) rfl
        let rest := (branch (y i)).path y
        have needed : extra ≤ (Q ++ rest).length := by
          apply Nat.le_of_not_gt
          intro short
          obtain ⟨w, hw, ne, onV, onQ⟩ := further (Q ++ rest) short
          have rw' : Respect V [u, v] Q r w := by
            intro k hk seen
            apply Eq.trans _ (ry k hk seen)
            rcases seen with h | h
            · exact onV k h
            · exact onQ k (List.mem_append.mpr (.inl h))
          have gw := (good w hw rw').next (onV i (sub inside))
          have eq := same_path_answer (branch (y i)) y w
            (fun k hk => onQ k (List.mem_append.mpr (.inr hk)))
          exact ne (gw.1.symm.trans (eq.trans gy.1))
        have lim : rest.length ≤ d - 1 := gy.2
        rw [List.length_append] at needed
        simp only [List.length_cons, List.length_nil]
        omega
      | @step U r _ nd _ answer cont =>
        have advance : ∀ x, Feasible c R x →
            Respect V (U.erase i) Q (answerAt r i (answer i)) x →
            Runs (branch (answer i)) (d - 1) f x := by
          intro x hx h
          have eq : x i = answer i := by
            simpa [answerAt] using h i nd.not_mem_erase (.inl (sub inside))
          apply (good x hx ?_).next eq
          intro k hk hv
          have ki : k ≠ i := fun e => hk (e ▸ inside)
          simpa [answerAt, ki] using h k (fun e => hk (List.mem_of_mem_erase e)) hv
        have sub' : U.erase i ⊆ V := fun _ hk => sub (List.mem_of_mem_erase hk)
        have bound := ih (answer i) (cont i inside) sub' Q advance
        rw [List.length_erase_of_mem inside] at bound
        omega
    · have advance : ∀ x, Feasible c R x → Respect V U (i :: Q) r x →
          Runs (branch (r i)) (d - 1) f x := by
        intro x hx h
        apply (good x hx ?_).next (h i inside (.inr List.mem_cons_self))
        intro k hk seen
        exact h k hk (seen.imp_right (List.mem_cons_of_mem i))
      have bound := ih (r i) p sub (i :: Q) advance
      rw [List.length_cons] at bound
      omega

theorem play_lower (ok : AdaptiveAtMost c R f d)
    (p : Plays V z (Reserve c R f V extra)) : V.length + extra ≤ d + 1 := by
  obtain ⟨t, solves, depth⟩ := ok
  exact reserve_bound t p (.refl _) [] (fun x hx _ => ⟨solves x hx, depth x hx⟩)

/-- A pair of free places costs one last question, plus the reserve. -/
theorem schedule_pairN (ok : AdaptiveAtMost c R f d) (nd : B.Nodup)
    (len : B.length = L.length + 2)
    (finish : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → (∀ k, k ∉ B → r k = z k) →
      ForkN c R f B extra r u v) : B.length + extra ≤ d + 1 := by
  apply play_lower (z := z) ok
  exact play_pair nd len fun u v U loc r vals off => endpoint (finish u v U loc r vals off)

/-- The marked place can be asked at any time. Its reply is fixed, and
    the other positions absorb the same reserve in either terminal case. -/
theorem schedule_markedN (ok : AdaptiveAtMost c R f d) (nd : B.Nodup) (miss : j ∉ B)
    (len : B.length = L.length + 2)
    (skip : ∀ (u : Fin m) (U : List (Fin m)), (u :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm (L ++ [a]) → (∀ k, k ∉ B → r k = z k) →
      ForkN c R f (j :: B) extra r u j)
    (seen : ∀ (u v : Fin m) (U : List (Fin m)), (u :: v :: U).Perm B →
      ∀ r : Row m, (U.map r).Perm L → r j = reply →
      (∀ k, k ∉ j :: B → r k = z k) → ForkN c R f (j :: B) extra r u v) :
    B.length + extra ≤ d := by
  have p : Plays (j :: B) z (Reserve c R f (j :: B) extra) := by
    apply play_marked (a := a) (reply := reply) nd miss len
    · intro u U loc r vals off
      exact endpoint (skip u U loc r vals off)
    · intro u v U loc r vals mark off
      exact endpoint (seen u v U loc r vals mark off)
  have h := play_lower ok p
  rw [List.length_cons] at h
  omega

#print axioms schedule_pairN
#print axioms schedule_markedN

end Transfers
