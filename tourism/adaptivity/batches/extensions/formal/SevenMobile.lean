import SevenFrame

/-!
# Choose the last mobile column encountered by an adaptive tree

The selected input may never be queried at that column. If the tree
does query it, all other mobile choices already occurred in the path.
-/
namespace Transfers.SevenTight

variable {x y : Row 7} {i j : Fin 7} {E Q : List (Fin 7)} {t : Tree 7}

def Last (E : List (Fin 7)) (i : Fin 7) (P : List (Fin 7)) : Prop :=
  ∀ L K, P = L ++ i :: K → ∀ j ∈ E, j ≠ i → j ∈ L

theorem Last.cover (p : Last E i Q) (hit : i ∈ Q) : E ⊆ Q := by
  obtain ⟨L,K,eq⟩ := List.append_of_mem hit
  intro j hj
  by_cases ji : j = i
  · exact ji ▸ hit
  rw [eq]
  exact List.mem_append_left _ (p L K eq j hj ji)

private theorem choose_aux (X : Fin 7 → Row 7) (base : Row 7)
    (same : ∀ i ∈ E, ∀ k, k ≠ i → X i k = base k)
    (t : Tree 7) (free : ∃ i ∈ E, i ∉ Q) :
    ∃ i ∈ E, i ∉ Q ∧ ∀ L K, t.path (X i) = L ++ i :: K →
      ∀ j ∈ E, j ≠ i → j ∈ Q ++ L := by
  induction t generalizing Q with
  | leaf b =>
    obtain ⟨i,hi,miss⟩ := free
    exact ⟨i,hi,miss,by simp [Tree.path]⟩
  | ask a next ih =>
    by_cases more : ∃ i ∈ E, i ∉ Q ++ [a]
    · obtain ⟨i,hi,miss,rule⟩ := ih (base a) more
      have ai : a ≠ i := fun eq => miss (by simp [eq])
      refine ⟨i,hi,fun h => miss (by simp [h]),?_⟩
      intro L K eq j hj ji
      rw [Tree.path,same i hi a ai] at eq
      cases L with
      | nil => exact False.elim (ai (List.cons.inj eq).1)
      | cons u L =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using rule L K tail j hj ji
    obtain ⟨i,hi,miss⟩ := free
    have ai : a = i := Decidable.byContradiction fun ne =>
      more ⟨i,hi,by simp [miss,Ne.symm ne]⟩
    refine ⟨i,hi,miss,?_⟩
    intro L K _ j hj ji
    apply List.mem_append_left
    exact Decidable.byContradiction fun h => more ⟨j,hj,by simp [h,ai,ji]⟩

theorem choose_last (X : Fin 7 → Row 7) (base : Row 7)
    (same : ∀ i ∈ E, ∀ k, k ≠ i → X i k = base k)
    (t : Tree 7) (free : ∃ i, i ∈ E) :
    ∃ i ∈ E, Last E i (t.path (X i)) := by
  obtain ⟨a,ha⟩ := free
  obtain ⟨i,hi,_,rule⟩ := choose_aux (Q := []) X base same t ⟨a,ha,by simp⟩
  exact ⟨i,hi,by simpa [Last] using rule⟩

theorem divergence (t : Tree 7) (ne : t.path x ≠ t.path y) :
    ∃ a L K, t.path y = L ++ a :: K ∧ L ⊆ t.path x ∧ a ∈ t.path x ∧ x a ≠ y a := by
  induction t with
  | leaf => exact False.elim (ne rfl)
  | ask i next ih =>
    rw [Tree.path,Tree.path] at ne ⊢
    by_cases same : x i = y i
    · rw [same] at ne ⊢
      obtain ⟨a,L,K,eq,sub,mem,diff⟩ := ih (y i) (fun h => ne (congrArg (List.cons i) h))
      exact ⟨a,i :: L,K,by simp [eq],List.cons_subset_cons i sub,List.mem_cons_of_mem i mem,diff⟩
    exact ⟨i,[],_,rfl,by simp,by simp,same⟩

theorem first_mobile (hx : i ∉ t.path x) (hi : i ∈ E)
    (p : Last E j (t.path y))
    (same : ∀ a ∈ t.path x, a ∈ t.path y → a ≠ j → x a = y a) :
    t.path x = t.path y := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨a,L,K,eq,sub,mem,diff⟩ := divergence t ne
  have aj : a = j := Decidable.byContradiction fun h =>
    diff (same a mem (by simp [eq]) h)
  subst a
  have ij : i ≠ j := fun e => hx (e ▸ mem)
  exact hx (sub (p L K eq i hi ij))

#print axioms choose_last
#print axioms first_mobile

end Transfers.SevenTight
