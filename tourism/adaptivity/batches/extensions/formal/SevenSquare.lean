import SevenFork

/-!
# Two independent choices of mobile position

Remove the first candidate queried from each list until a single
candidate remains. The resulting path pays for the entire list whenever
it reads its active position.
-/
namespace Transfers.SevenTight

variable {R : Nat} {c x : Row 7} {V : Int} {t : Tree 7}
variable {E F : List (Fin 7)}

private theorem shrink (E : List (Fin 7)) (has : E ≠ []) (k : Fin 7) :
    ∃ S : List (Fin 7), S ≠ [] ∧ S ⊆ E ∧ E ⊆ k :: S ∧
      (∀ i ∈ S, ∀ j ∈ S, k = i ↔ k = j) ∧ (k ∈ S → ∀ i ∈ E, i = k) := by
  by_cases free : ∃ i ∈ E, i ≠ k
  · let S := E.filter (fun i => decide (i ≠ k))
    have spec (i) : i ∈ S ↔ i ∈ E ∧ i ≠ k := by simp [S]
    obtain ⟨i,hi,ik⟩ := free
    have away : k ∉ S := fun h => (spec k |>.mp h).2 rfl
    refine ⟨S,fun e => by have := (spec i).mpr ⟨hi,ik⟩; simp [e] at this,
      fun _ h => ((spec _).mp h).1,?_,?_,fun h => False.elim (away h)⟩
    · intro j hj
      by_cases jk : j = k
      · exact List.mem_cons.mpr (.inl jk)
      exact List.mem_cons.mpr (.inr ((spec j).mpr ⟨hj,jk⟩))
    intro a ha b hb
    simp [Ne.symm ((spec a).mp ha).2,Ne.symm ((spec b).mp hb).2]
  have only (i) (hi : i ∈ E) : i = k := Decidable.byContradiction fun neq => free ⟨i,hi,neq⟩
  exact ⟨E,has,fun _ h => h,fun _ h => List.mem_cons_of_mem k h,
    fun i hi j hj => by rw [only i hi,only j hj],fun _ => only⟩

theorem square (X : Fin 7 → Fin 7 → Row 7)
    (same : ∀ k i j a b, (k = i ↔ k = a) → (k = j ↔ k = b) → X i j k = X a b k)
    (t : Tree 7) (left : E ≠ []) (right : F ≠ []) :
    ∃ i ∈ E, ∃ j ∈ F,
      (i ∈ t.path (X i j) → E ⊆ t.path (X i j)) ∧
      (j ∈ t.path (X i j) → F ⊆ t.path (X i j)) := by
  induction t generalizing E F with
  | leaf =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ left
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ right
    exact ⟨i,hi,j,hj,by simp [Tree.path]⟩
  | ask k next ih =>
    obtain ⟨S,hs,se,es,eqS,sk⟩ := shrink E left k
    obtain ⟨T,ht,tf,ft,eqT,tk⟩ := shrink F right k
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hs
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ht
    obtain ⟨i,hi,j,hj,x,y⟩ := ih (X a b k) hs ht
    refine ⟨i,se hi,j,tf hj,?_⟩
    rw [Tree.path,same k i j a b (eqS _ hi _ ha) (eqT _ hj _ hb)]
    constructor
    · intro hit
      rcases List.mem_cons.mp hit with e|h
      · exact fun z hz => List.mem_cons.mpr (.inl (sk (e ▸ hi) z hz))
      exact List.Subset.trans es (List.cons_subset_cons k (x h))
    intro hit
    rcases List.mem_cons.mp hit with e|h
    · exact fun z hz => List.mem_cons.mpr (.inl (tk (e ▸ hj) z hz))
    exact List.Subset.trans ft (List.cons_subset_cons k (y h))

theorem Shallow.unit_fork (g : Shallow c R V t)
    (X : Fin 7 → Fin 7 → Row 7)
    (same : ∀ k i j a b, (k = i ↔ k = a) → (k = j ↔ k = b) → X i j k = X a b k)
    (force : ∀ i ∈ [(2 : Fin 7),3], ∀ j ∈ [(5 : Fin 7),6],
      Feasible c R (X i j) ∧ i ∈ t.path (X i j) ∧
      (j ∈ t.path (X i j) ∨ [0,1] ⊆ t.path (X i j))) : False := by
  obtain ⟨i,hi,j,hj,li,lj⟩ := square X same t (E := [2,3]) (F := [5,6]) (by decide) (by decide)
  obtain ⟨hx,hit,alt⟩ := force i hi j hj
  have len := g.budget _ hx
  rcases alt with yes|yes
  · have nd : ([(2 : Fin 7),3] ++ [5,6]).Nodup := by decide
    have bad := nd.length_le_of_subset (List.append_subset.mpr ⟨li hit,lj yes⟩)
    change 4 ≤ _ at bad
    omega
  have nd : ([(2 : Fin 7),3] ++ [0,1]).Nodup := by decide
  have bad := nd.length_le_of_subset (List.append_subset.mpr ⟨li hit,yes⟩)
  change 4 ≤ _ at bad
  omega

#print axioms square
#print axioms Shallow.unit_fork

end Transfers.SevenTight
