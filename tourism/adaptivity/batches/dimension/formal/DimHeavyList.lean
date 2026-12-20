import DimCover

/-!
# The heavy group W

As in SingleProduct, leave a threshold value and a positive value for
the last two queries. A singleton with value s needs only its last slot.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d s t : Nat} {u v : Int}
  {W Q B D : List (Fin m)} {i j a b : Fin m} {M : List Nat}

private theorem reserve (nd : W.Nodup) (small : ∀ t ∈ W, z t ≤ s)
    (many : s + 1 ≤ (W.map z).sum) :
    ∃ (a : Nat) (L : List Nat), 0 < a ∧ a ≤ s ∧ W.length = L.length + 2 ∧
      (W.map z).sum = s + a + L.sum ∧ ∀ n ∈ L, n ≤ s := by
  have upper := mass_sum_le (y := fun _ => s) small
  have pos : 0 < s := by
    by_cases zero : s = 0
    · simp [zero, List.map_const', List.sum_replicate_nat] at upper
      omega
    · omega
  cases W with
  | nil => simp at many
  | cons i W =>
    cases W with
    | nil =>
      have := small i List.mem_cons_self
      simp at many
      omega
    | cons j T =>
      let n := ((i :: j :: T).map z).sum
      let a := min s (n - s)
      have range : 0 < a ∧ a ≤ s ∧ s + a ≤ n := by
        change s + 1 ≤ n at many
        unfold a
        omega
      have rem : n - s - a ≤ (T.map fun _ => s).sum := by
        change n ≤ _ at upper
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at upper
        unfold a
        omega
      have nt := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      obtain ⟨w, sum, bound, _⟩ := allocate_bounded nt z (fun _ => 0) (fun _ => s)
        (n - s - a) (fun _ _ => Nat.zero_le _)
        (by simp [List.map_const', List.sum_replicate_nat]) rem
      refine ⟨a, T.map w, range.1, range.2.1, by simp, ?_, ?_⟩
      · change n = _
        omega
      · intro b hb
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        exact (bound t ht).2

theorem heavy_list (nd : W.Nodup) (small : ∀ a ∈ W, z a ≤ s) (pos : 0 < s)
    (heavy : s < (W.map z).sum ∨ (W ≠ [] ∧ ∀ a ∈ W, s ≤ z a)) :
    ∃ M t, W.length = (M ++ [t]).length ∧ (M ++ [t]).sum = (W.map z).sum ∧
      (∀ n ∈ M ++ [t], n ≤ s) ∧ 0 < t ∧ (M = [] ∨ ∃ L, M = L ++ [s]) := by
  by_cases many : s < (W.map z).sum
  · obtain ⟨t,L,lo,hi,len,sum,values⟩ := reserve nd small many
    refine ⟨L ++ [s],t,by simp [len],?_,?_,lo,.inr ⟨L,rfl⟩⟩
    · rw [sum]
      simp only [List.sum_append,List.sum_cons,List.sum_nil]
      omega
    intro n hn
    simp only [List.mem_append,List.mem_singleton] at hn
    rcases hn with (h | rfl) | rfl
    · exact values _ h
    · exact Nat.le_refl _
    exact hi
  obtain ⟨ne,all⟩ := heavy.resolve_left many
  obtain ⟨a,P,rfl⟩ := List.exists_cons_of_ne_nil ne
  have eq : z a = s := Nat.le_antisymm (small _ List.mem_cons_self) (all _ List.mem_cons_self)
  cases P with
  | nil => exact ⟨[],s,rfl,by simp [eq],by simp,pos,.inl rfl⟩
  | cons b P =>
    have := all b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons] at many
    omega

structure FinalSlot (W Q : List (Fin m)) (M : List Nat) (s : Nat)
    (x : Row m) (a : Fin m) : Prop where
  mem : a ∈ W
  pos : 0 < x a
  last : a ∈ Q → W ⊆ Q
  ordered : ∃ D, inOrder W Q = D ++ [a] ∧ D.length = M.length
  two : ¬ OneFree W Q → ∃ b ∈ W, b ≠ a ∧ b ∉ Q ∧ x b = s

theorem final_slot (nw : W.Nodup) (nq : Q.Nodup)
    (sup : Supplies W Q (M ++ [t]) x) (pos : 0 < t)
    (reserve : M = [] ∨ ∃ L, M = L ++ [s]) :
    ∃ a, FinalSlot W Q M s x a := by
  obtain ⟨T,a,order,len,xa⟩ := last_value sup
  have perm := inOrder_perm nw nq
  rw [order] at perm
  have aw := perm.subset (show a ∈ T ++ [a] by simp)
  have last (aq : a ∈ Q) : W ⊆ Q := by
    intro b hb
    rcases List.mem_append.mp (perm.mem_iff.mpr hb) with ht | h
    · exact prior_known order aq ht
    exact (List.mem_singleton.mp h).symm ▸ aq
  refine ⟨a,aw,by rw [xa]; exact pos,last,⟨T,order,len⟩,?_⟩
  intro unseen
  rcases reserve with nil | ⟨L,eq⟩
  · have empty : T = [] := List.length_eq_zero_iff.mp (by rw [len,nil]; rfl)
    have all : W ⊆ a :: Q := by
      intro b hb
      have eq := perm.mem_iff.mpr hb
      simp [empty] at eq
      simp [eq]
    exact False.elim (unseen ⟨a,aw,all⟩)
  have rest : T.map x = L ++ [s] := by
    unfold Supplies at sup
    rw [order,eq] at sup
    have rev := congrArg List.reverse sup
    simp at rev
    exact rev.2
  obtain ⟨P,b,shape,_,xb⟩ := last_value rest
  have order' : inOrder W Q = P ++ [b,a] := by simp [order,shape]
  have nd := perm.nodup_iff.mpr nw
  rw [shape,List.append_assoc] at nd
  have ba : b ≠ a := by simpa using (List.nodup_append.mp nd).2.1
  exact ⟨b,perm.subset (by simp [shape]),ba,(two_hidden nw nq order' unseen).1,xb⟩

theorem FinalSlot.charge (slot : FinalSlot W Q M s x a) (nw : W.Nodup) (nq : Q.Nodup)
    (jw : j ∉ W) :
    ∃ f, (f = j ∨ f = a) ∧ Charges (markRule W j M.length) Q f ∧
      (f ∈ Q → j ∈ Q ∧ W ⊆ Q) := by
  obtain ⟨D,order,len⟩ := slot.ordered
  obtain ⟨f,roles,early,late,pay⟩ := mark_at nw nq jw order
  rw [len] at pay
  refine ⟨f,roles,pay,?_⟩
  intro hf
  rcases roles with fj | fa
  · have jq : j ∈ Q := fj ▸ hf
    have past := late fj jq
    have count := (inOrder_perm nw nq).length_eq
    rw [order,List.length_append] at count
    exact ⟨jq,seen_full nq (by simp only [List.length_cons,List.length_nil] at count; omega)⟩
  exact ⟨early fa,slot.last (fa ▸ hf)⟩

end Transfers.Dimension
