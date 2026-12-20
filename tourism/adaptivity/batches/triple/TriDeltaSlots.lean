import TriDeltaPlan

/-!
# Which reserved entries are still hidden?

A trace orders positions, so the roles of equal numerical entries are
distinct. The final question count uses only the following alternatives.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}
variable {mode : Mode}

private theorem hidden_suffix (tr : Trace Q M P D) (nd : M.Nodup)
    (loc : P ++ D = U ++ Y) (size : Y.length ≤ D.length) : ∀ i ∈ Y, i ∉ Q := by
  have clean := tr.perm.symm.nodup nd
  rw [loc] at clean
  have len := congrArg List.length loc
  rw [List.length_append, List.length_append] at len
  have le : P.length ≤ U.length := by omega
  have sub : P ⊆ U := by
    have eq : P = U.take P.length := by
      rw [← List.take_append_of_le_length le (l₂ := Y), ← loc, List.take_left]
    exact fun {_} h => (List.take_sublist _ _).subset (eq ▸ h)
  intro i hi inQ
  have hit := tr.perm.subset (show i ∈ P ++ D by rw [loc]; exact List.mem_append_right _ hi)
  exact apart clean (sub (tr.known inQ hit)) hi

private theorem hidden_last (tr : Trace Q M P D) (nd : M.Nodup)
    (loc : P ++ D = U ++ [i, j]) (size : 1 ≤ D.length) : j ∉ Q := by
  have eq : P ++ D = (U ++ [i]) ++ [j] := by simp [loc]
  exact hidden_suffix tr nd eq size j List.mem_cons_self

private theorem split_map (vals : P.map x = S ++ T) :
    ∃ U D, P = U ++ D ∧ U.map x = S ∧ D.map x = T := by
  exact ⟨P.take S.length, P.drop S.length, (List.take_append_drop _ _).symm,
    by rw [List.map_take, vals, List.take_left], by rw [List.map_drop, vals, List.drop_left]⟩

theorem split_order (vals : P.map x = B.map α ++ S ++ T) :
    ∃ U O Z, P = (U ++ O) ++ Z ∧ U.map x = B.map α ∧ O.map x = S ∧ Z.map x = T := by
  obtain ⟨V, Z, loc, front, last⟩ := split_map vals
  obtain ⟨U, O, mid, saved, fixed⟩ := split_map front
  exact ⟨U, O, Z, by rw [loc, mid], saved, fixed, last⟩

private theorem pair {a b : Nat} (vals : U.map x = [a,b]) :
    ∃ i j, U = [i,j] ∧ x i = a ∧ x j = b := by
  match U with
  | i :: j :: [] => simp at vals; exact ⟨i,j,rfl,vals⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at vals

inductive Status (c x : Row m) (Q M L X : List (Fin m)) (d t k : Nat) (g : Fin m) : Prop where
  | done (zero : k = 0)
  | single (free : g ∉ Q) (three : d = 3) (room : (L.map x).sum < H c L t)
  | both (free : g ∉ Q)
      (spare : ∃ h ∈ M, h ∉ X ∧ h ∉ Q ∧ x h < t)
  | early (free : g ∉ Q) (one : k = 1) (used : ¬ Untouched Q L)
  | ordinary (one : k = 1)
      (spare : ∃ h ∈ M, h ∉ X ∧ h ∉ Q ∧
        (Untouched Q L ∨ (0 < x h ∧ (L.map x).sum < H c L t)))

variable {Z O : List (Fin m)}

/-- A last entry is either the raised level itself or the ordinary
entry, which has received the tail unit exactly in the late case. -/
theorem slots (plan : Plan c R d u v W L α t q S r w)
    (tr : Trace Q M P D) (nd : M.Nodup) (loc : P ++ D = U ++ Z)
    (ok : mode.valid (d = 3) (Untouched Q L) D.length)
    (vals : Z.map x = mode.last t q) (tail : Agree L x (mode.base r w)) :
    ∃ g ∈ Z, x g = t + 1 ∧ (∀ a ∈ Z, a ≠ g → x a ≤ t) ∧
      ∀ X : List (Fin m), (∀ h ∈ Z, h ≠ g → h ∉ X) → Status c x Q M L X d t D.length g := by
  have nz := tr.perm.symm.nodup nd
  rw [loc] at nz
  have clean := (List.nodup_append.mp nz).2.1
  have sub : Z ⊆ M := fun {_} h => tr.perm.subset
    (by rw [loc]; exact List.mem_append_right _ h)
  have lt := plan.last
  have choose (g h) (perm : Z.Perm [g,h]) (xg : x g = t + 1) (xh : x h ≤ t)
      (whenHidden : 0 < D.length → ∀ X : List (Fin m), h ∉ X → Status c x Q M L X d t D.length g) :
      ∃ g ∈ Z, x g = t + 1 ∧ (∀ a ∈ Z, a ≠ g → x a ≤ t) ∧
        ∀ X : List (Fin m), (∀ h ∈ Z, h ≠ g → h ∉ X) → Status c x Q M L X d t D.length g := by
    have ne : h ≠ g := Ne.symm (by simpa using perm.nodup clean)
    refine ⟨g, perm.mem_iff.mpr (by simp), xg, ?_, ?_⟩
    · intro a ha ag
      have eq : a = h := by simpa [ag] using perm.mem_iff.mp ha
      exact eq.symm ▸ xh
    · intro X sep
      by_cases zero : D.length = 0
      · exact .done zero
      exact whenHidden (by omega) X (sep h (perm.mem_iff.mpr (by simp)) ne)
  cases mode with
  | single =>
    have len := congrArg List.length vals
    rw [List.length_map, Mode.last] at len
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp len
    have xg : x g = t + 1 := by simpa [Mode.last] using vals
    refine ⟨g, List.mem_cons_self, xg, by simp, ?_⟩
    intro X _
    by_cases zero : D.length = 0
    · exact .done zero
    have free := hidden_suffix tr nd loc (by simp; omega) g List.mem_cons_self
    exact .single free ok (by rw [List.map_congr_left tail]; exact (plan.room ok).2)
  | initial =>
    obtain ⟨g,h,rfl,xg,xh⟩ := pair (show Z.map x = [t + 1,q] from vals)
    apply choose g h (.refl _) xg (by omega)
    intro pos X out
    have hm := sub (show h ∈ [g,h] by simp)
    by_cases one : D.length = 1
    · exact .ordinary one ⟨h, hm, out, hidden_last tr nd loc pos,
        .inl (ok.2.resolve_right (by omega))⟩
    have free := hidden_suffix tr nd loc (by simp; omega)
    exact .both (free g (by simp)) ⟨h, hm, out, free h (by simp), by omega⟩
  | early =>
    obtain ⟨h,g,rfl,xh,xg⟩ := pair (show Z.map x = [q,t + 1] from vals)
    apply choose g h (List.Perm.swap g h []) xg (by omega)
    intro pos X out
    by_cases one : D.length = 1
    · exact .early (hidden_last tr nd loc pos) one ok.2
    have free := hidden_suffix tr nd loc (by simp; omega)
    exact .both (free g (by simp)) ⟨h, sub (by simp), out, free h (by simp), by omega⟩
  | late =>
    obtain ⟨g,h,rfl,xg,xh⟩ := pair (show Z.map x = [t + 1,q + 1] from vals)
    apply choose g h (.refl _) xg (by omega)
    intro pos X out
    have := ok.2.2
    have lt' : (L.map w).sum < H c L t := by
      have := plan.less
      have := plan.le
      omega
    exact .ordinary (by omega) ⟨h, sub (by simp), out, hidden_last tr nd loc pos,
      .inr ⟨by omega, by rw [List.map_congr_left tail]; exact lt'⟩⟩

#print axioms slots

end Transfers.Triple.Delta
