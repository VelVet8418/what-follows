import DimCore

/-!
# Replies determined by the order of fresh questions

The rule sees only the preceding distinct queries, in order. To rule out
a tree it suffices to show that each such history up to the depth budget
admits a pair of feasible completions with opposite decisions.
-/

namespace Transfers.Dimension

variable {m : Nat} {c x y : Row m} {R d : Nat} {f : Row m → Bool}
variable {Q B H A C : List (Fin m)} {i : Fin m}

abbrev Rule (m : Nat) := List (Fin m) → Fin m → Nat

def Follows (rule : Rule m) (Q : List (Fin m)) (x : Row m) : Prop :=
  ∀ A i C, Q = A ++ i :: C → x i = rule A i

def OpenAt (c : Row m) (R : Nat) (f : Row m → Bool)
    (rule : Rule m) (Q : List (Fin m)) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧ Follows rule Q x ∧ Agree Q x y

theorem obstruction (ok : AdaptiveAtMost c R f d) (rule : Rule m)
    (openAt : ∀ Q, Q.Nodup → Q.length ≤ d → OpenAt c R f rule Q) : False := by
  obtain ⟨tree, solves, depth⟩ := ok
  have impossible (tree : Tree m) (Q : List (Fin m)) (left : Nat) (nd : Q.Nodup)
      (len : Q.length + left ≤ d)
      (runs : ∀ x, Feasible c R x → Follows rule Q x → Runs tree left f x) : False := by
    induction tree generalizing Q left with
    | leaf b =>
      obtain ⟨x,y,hx,hy,flip,seen,same⟩ := openAt Q nd (by omega)
      have sy : Follows rule Q y := by
        intro A i C eq
        exact (same i (by simp [eq])).symm.trans (seen A i C eq)
      exact flip ((runs x hx seen).1.symm.trans (runs y hy sy).1)
    | ask i next ih =>
      obtain ⟨x,_,hx,_,_,seen,_⟩ := openAt Q nd (by omega)
      have pos := (runs x hx seen).positive
      by_cases known : i ∈ Q
      · obtain ⟨A,C,eq⟩ := List.mem_iff_append.mp known
        apply ih (rule A i) Q (left-1) nd (by omega)
        exact fun w hw prior => (runs w hw prior).next (prior A i C eq)
      · have fresh : (Q ++ [i]).Nodup := by
          refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
          intro a ha b hb e
          exact known ((e.trans (List.mem_singleton.mp hb)) ▸ ha)
        apply ih (rule Q i) (Q ++ [i]) (left-1) fresh (by simp; omega)
        intro w hw prior
        have old : Follows rule Q w := by
          intro A j C eq
          exact prior A j (C ++ [i]) (by simp [eq])
        exact (runs w hw old).next (prior Q i [] rfl)
  exact impossible tree [] d (by simp) (by simp)
    (fun x hx _ => ⟨solves x hx,depth x hx⟩)

def seen (B Q : List (Fin m)) := Q.filter (fun i => decide (i ∈ B))
def free (B Q : List (Fin m)) := B.filter (fun i => decide (i ∉ Q))
def inOrder (B Q : List (Fin m)) := seen B Q ++ free B Q

@[simp] theorem mem_seen : i ∈ seen B Q ↔ i ∈ Q ∧ i ∈ B := by simp [seen]
@[simp] theorem mem_free : i ∈ free B Q ↔ i ∈ B ∧ i ∉ Q := by simp [free]

theorem seen_nd (nd : Q.Nodup) : (seen B Q).Nodup := List.filter_sublist.nodup nd
theorem free_nd (nd : B.Nodup) : (free B Q).Nodup := List.filter_sublist.nodup nd

theorem inOrder_perm (nb : B.Nodup) (nq : Q.Nodup) : (inOrder B Q).Perm B := by
  have nd : (inOrder B Q).Nodup := by
    refine List.nodup_append.mpr ⟨seen_nd nq, free_nd nb, ?_⟩
    intro a ha b hb eq
    exact (mem_free.mp hb).2 (eq ▸ (mem_seen.mp ha).1)
  apply (List.perm_ext_iff_of_nodup nd nb).mpr
  intro i
  by_cases q : i ∈ Q <;> simp [inOrder,q]

theorem prior_known {T : List (Fin m)}
    (order : inOrder B Q = A ++ i :: T) (hi : i ∈ Q) : A ⊆ Q := by
  rcases List.append_eq_append_iff.mp order with ⟨L,_,fr⟩ | ⟨L,pr,_⟩
  · have : i ∈ free B Q := by simp [fr]
    exact False.elim ((mem_free.mp this).2 hi)
  · intro j hj
    exact (mem_seen.mp (show j ∈ seen B Q by simp [pr,hj])).1

def offer (B : List (Fin m)) (L : List Nat) (Q : List (Fin m)) : Nat :=
  L[(seen B Q).length]?.getD 0

def Supplies (B Q : List (Fin m)) (L : List Nat) (x : Row m) : Prop :=
  (inOrder B Q).map x = L

variable {L : List Nat} {v : Nat}

theorem Supplies.reply (assign : Supplies B Q L x)
    (eq : Q = A ++ i :: C) (hi : i ∈ B) : x i = offer B L A := by
  have shape : inOrder B Q = seen B A ++ i :: (seen B C ++ free B Q) := by
    simp [inOrder, seen, eq, hi]
  unfold Supplies at assign
  rw [shape, List.map_append, List.map_cons] at assign
  unfold offer
  rw [← assign, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  rfl

private theorem realize (B : List (Fin m)) (L : List Nat)
    (nd : B.Nodup) (len : B.length = L.length) (z : Row m) :
    ∃ r : Row m, B.map r = L ∧ ∀ i, i ∉ B → r i = z i := by
  induction B generalizing L with
  | nil =>
    have e : L = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨z, e.symm, fun _ _ => rfl⟩
  | cons i B ih =>
    obtain ⟨v, L, rfl⟩ := List.exists_cons_of_ne_nil
      (show L ≠ [] by intro e; simp [e] at len)
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r, vals, off⟩ := ih L tail (by simpa using len)
    refine ⟨answerAt r i v, ?_, ?_⟩
    · have eq : B.map (answerAt r i v) = B.map r := by
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ i := fun e => miss (e ▸ hk)
        simp [answerAt, ne]
      rw [List.map_cons, eq, vals]
      simp [answerAt]
    · intro k hk
      simp at hk
      simp [answerAt, hk.1, off k hk.2]

theorem supply (z : Row m) (nb : B.Nodup) (nq : Q.Nodup) (len : B.length = L.length) :
    ∃ x, Supplies B Q L x ∧ (B.map x).Perm L ∧ ∀ i, i ∉ B → x i = z i := by
  have p := inOrder_perm nb nq
  obtain ⟨x,vals,off⟩ := realize _ _ (p.nodup_iff.mpr nb) (p.length_eq.trans len) z
  exact ⟨x,vals,vals ▸ (p.symm.map x),fun i h => off i (fun a => h (p.subset a))⟩

end Transfers.Dimension
