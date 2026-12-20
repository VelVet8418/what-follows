import TriTrace

/-!
# A reply list whose last two entries depend on tail queries

We record an order of all queried and unqueried members of the pool.
When the first tail question arrives the order stays fixed, but the
suffix of values may change. Its already issued past is unchanged.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}

def Untouched (Q L : List (Fin m)) := ∀ i ∈ L, i ∉ Q

inductive Mode where
  | single
  | initial
  | early
  | late

def Mode.last (t q : Nat) : Mode → List Nat
  | .single => [t + 1]
  | .initial => [t + 1, q]
  | .early => [q, t + 1]
  | .late => [t + 1, q + 1]

def Mode.base (r w : Row m) : Mode → Row m
  | .late => w
  | _ => r

/-- A late adjustment is made while the last pool value is still
hidden. Once the pool has been exhausted no further adjustment is needed. -/
def Mode.valid (solo fresh : Prop) (k : Nat) : Mode → Prop
  | .single => solo
  | .initial => ¬solo ∧ (fresh ∨ k = 0)
  | .early => ¬solo ∧ ¬fresh
  | .late => ¬solo ∧ ¬fresh ∧ k ≤ 1

def Schedule (M L : List (Fin m)) (S : List Nat) (solo : Prop) (t q : Nat)
    (r w : Row m) (Q : List (Fin m)) (x : Row m) : Prop :=
  ∃ P D, ∃ mode : Mode, Trace Q M P D ∧ mode.valid solo (Untouched Q L) D.length ∧
    (P ++ D).map x = S ++ mode.last t q ∧ ∀ k, k ∉ M → x k = mode.base r w k

variable {solo : Prop} {mode : Mode}

theorem start (nd : M.Nodup)
    (len : ∀ mode : Mode, mode.valid solo True M.length →
      M.length = (S ++ mode.last t q).length) (r w : Row m) (L : List (Fin m)) :
    ∃ x, Schedule M L S solo t q r w [] x := by
  obtain ⟨mode, valid⟩ : ∃ mode : Mode, mode.valid solo True M.length := by
    by_cases h : solo
    · exact ⟨.single, h⟩
    exact ⟨.initial, h, .inl trivial⟩
  obtain ⟨x, values, off⟩ := assign _ _ nd (len mode valid) (mode.base r w)
  have fresh : Untouched [] L := fun _ _ => by simp
  exact ⟨x, [], M, mode, ⟨.refl _, by simp, by simp⟩, by rwa [show Untouched [] L = True from
    propext (iff_true_intro fresh)], values, off⟩

private theorem first_tail (ok : mode.valid solo True k)
    (count : P.length + k = (S ++ mode.last t q).length) :
    ∃ m' : Mode, m'.valid solo False k ∧
      (S ++ mode.last t q).length = (S ++ m'.last t q).length ∧
      (S ++ mode.last t q).take P.length = (S ++ m'.last t q).take P.length := by
  cases mode with
  | single => exact ⟨.single, ok, rfl, rfl⟩
  | early => exact False.elim (ok.2 trivial)
  | late => exact False.elim (ok.2.1 trivial)
  | initial =>
    by_cases done : k = 0
    · exact ⟨.initial, ⟨ok.1, .inr done⟩, rfl, rfl⟩
    simp only [Mode.last, List.length_append, List.length_cons, List.length_nil] at count
    by_cases one : k = 1
    · refine ⟨.late, ⟨ok.1, id, by omega⟩, by simp [Mode.last], ?_⟩
      have size : P.length = (S ++ [t + 1]).length := by simp; omega
      have form (b) : S ++ [t + 1, b] = (S ++ [t + 1]) ++ [b] := by simp
      rw [Mode.last, Mode.last, form, form, size, List.take_left, List.take_left]
    · have le : P.length ≤ S.length := by omega
      exact ⟨.early, ⟨ok.1, id⟩, by simp [Mode.last],
        by rw [List.take_append_of_le_length le, List.take_append_of_le_length le]⟩

theorem schedule_step (nd : M.Nodup) (apart : ∀ i ∈ M, i ∉ L)
    (same : ∀ i, i ∉ L → r i = w i) : Extends (Schedule M L S solo t q r w) := by
  rintro Q x _ ⟨P, D, mode, h, ok, vals, off⟩ i fresh
  by_cases tail : i ∈ L
  · have outside : i ∉ M := fun hit => apart i hit tail
    have used : ¬Untouched (i :: Q) L := fun none => none i tail List.mem_cons_self
    have next := h.skip outside
    by_cases clear : Untouched Q L
    · rw [show Untouched Q L = True from propext (iff_true_intro clear)] at ok
      have count : P.length + D.length = (S ++ mode.last t q).length := by
        rw [← vals, List.length_map, List.length_append]
      obtain ⟨m', good, len, past⟩ := first_tail (P := P) ok count
      have clean := h.perm.symm.nodup nd
      obtain ⟨y, order, rest⟩ := assign _ (S ++ m'.last t q) clean
        (by rw [List.length_append, count]; exact len) (m'.base r w)
      have unchanged := same_past vals order past
      have out (a) (ha : a ∉ M) : y a = m'.base r w a :=
        rest a (fun hit => ha (h.perm.subset hit))
      refine ⟨y, ⟨P, D, m', next, ?_, order, out⟩, ?_⟩
      · rwa [show Untouched (i :: Q) L = False from propext (iff_false_intro used)]
      intro a ha
      by_cases am : a ∈ M
      · exact unchanged a (h.known ha am)
      have al : a ∉ L := fun hit => clear a hit ha
      rw [off a am, out a am]
      cases mode <;> cases m' <;> simp [Mode.base, same a al]
    · have eq : Untouched (i :: Q) L = Untouched Q L := propext
        ⟨fun e => False.elim (used e), fun e => False.elim (clear e)⟩
      exact ⟨x, ⟨P, D, mode, next, by rwa [eq], vals, off⟩, fun _ _ => rfl⟩
  have stable : Untouched (i :: Q) L = Untouched Q L := by
    apply propext
    exact ⟨fun a k hk hq => a k hk (List.mem_cons_of_mem _ hq),
      fun a k hk hit => (List.mem_cons.mp hit).elim
        (fun eq => tail (eq ▸ hk)) (a k hk)⟩
  by_cases inside : i ∈ M
  · have next := h.more nd fresh inside
    have len := next.perm.length_eq.trans (h.perm.length_eq.symm.trans
      ((List.length_map x).symm.trans (congrArg List.length vals)))
    obtain ⟨y, order, rest⟩ := assign _ _ (next.perm.symm.nodup nd) len (mode.base r w)
    have out (a) (ha : a ∉ M) : y a = mode.base r w a :=
      rest a (fun hit => ha (next.perm.subset hit))
    refine ⟨y, ⟨_, _, mode, next, ?_, order, out⟩, ?_⟩
    · rw [stable]
      have le := (List.erase_sublist (a := i) (l := D)).length_le
      cases mode <;> simp only [Mode.valid] at ok ⊢
      · exact ok
      · exact ⟨ok.1, ok.2.imp_right (by omega)⟩
      · exact ok
      · exact ⟨ok.1, ok.2.1, by omega⟩
    rw [List.append_assoc] at order
    have fixed := same_past vals order rfl
    intro a ha
    by_cases am : a ∈ M
    · exact fixed a (h.known ha am)
    · exact (off a am).trans (out a am).symm
  exact ⟨x, ⟨_, _, mode, h.skip inside, by rwa [stable], vals, off⟩, fun _ _ => rfl⟩

#print axioms schedule_step

end Transfers.Triple.Delta
