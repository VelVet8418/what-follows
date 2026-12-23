import BalanceTree

/-!
# Sums of the k largest reply classes

Occupancy is expressed by an exact integer threshold, without sorting a
vector or fixing the number of nonempty leaves. This includes k = 0,
ties, an empty domain, and trees that stop early or repeat a question.
-/

namespace Transfers.Balance
open scoped Classical

variable {m R k n : Nat} {c base : Row m} {Q E : List (Fin m)}
  {rows boxes : List (Row m)} {P : Row m → Prop}

/-- At least n different inputs in at most k classes of the transcript.
Only representatives from the selected inputs may be used. -/
def Fits (P : Row m → Prop) (read : Row m → List (Fin m)) (k n : Nat) :=
  ∃ rows boxes : List (Row m), rows.Nodup ∧ n ≤ rows.length ∧ boxes.length ≤ k ∧
    boxes ⊆ rows ∧ (∀ x ∈ rows, P x) ∧
    ∀ x ∈ rows, ∃ y ∈ boxes, Agree (read y) y x

/-- Select one new representative for each old class actually used. -/
theorem representatives (f : Row m → Row m) (Q : List (Fin m))
    (rows boxes : List (Row m)) :
    ∃ names : List (Row m), names.length ≤ boxes.length ∧ names ⊆ rows ∧
      ∀ z ∈ boxes, ∀ x ∈ rows, Agree Q z (f x) →
        ∃ y ∈ names, Agree Q (f y) (f x) := by
  induction boxes with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨names,len,sub,rest⟩ := ih
    by_cases h : ∃ x ∈ rows, Agree Q z (f x)
    · obtain ⟨y,hy,eq⟩ := h
      refine ⟨y::names,by simpa using len,List.cons_subset.mpr ⟨hy,sub⟩,?_⟩
      intro b hb x hx same
      rcases List.mem_cons.mp hb with rfl|later
      · exact ⟨y,List.mem_cons_self,trans (sym eq) same⟩
      obtain ⟨w,hw,agree⟩ := rest _ later x hx same
      exact ⟨w,List.mem_cons_of_mem _ hw,agree⟩
    refine ⟨names,by rw [List.length_cons]; omega,sub,?_⟩
    intro b hb x hx same
    rcases List.mem_cons.mp hb with rfl|later
    · exact (h ⟨x,hx,same⟩).elim
    exact rest b later x hx same

theorem fits_of_images (T : Tree m)
    (push : ∀ rows : List (Row m), (∀ x ∈ rows, OpenRow c R E base x) →
      ∃ u tag, Image (fun x => x ∈ rows) id c R E base Q T u tag)
    (fit : Fits (OpenRow c R E base) (fun _ => Q) k n) :
    Fits (OpenRow c R E base) T.path k n := by
  obtain ⟨rows,boxes,nd,len,few,_,valid,cover⟩ := fit
  obtain ⟨u,tag,move⟩ := push _ valid
  obtain ⟨names,short,sub,pick⟩ := representatives tag Q rows boxes
  refine ⟨rows.map u,names.map u,?_,by simpa using len,by simpa using Nat.le_trans short few,
    ?_,?_,?_⟩
  · change List.Pairwise (· ≠ ·) (rows.map u)
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun hx hy ne eq => ne (move.inject _ _ hx hy eq)) nd)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (sub hy)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact move.valid y hy
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,eq⟩ := cover (tag a) (move.stays a ha)
  obtain ⟨b,hb,agree⟩ := pick z hz a ha eq
  exact ⟨u b,List.mem_map_of_mem hb,move.group b a (sub hb) ha agree⟩

/-- Every threshold achievable by a capacity prefix is achievable by
some k leaves of any tree with the same question budget, even after
conditioning on the replies at E. -/
theorem top_k_after (T : Tree m) (top : Top c E Q) (bound : Within T c R E base Q.length)
    (fit : Fits (OpenRow c R E base) (fun _ => Q) k n) :
    Fits (OpenRow c R E base) T.path k n := by
  exact fits_of_images T (fun _ ok => transport T top bound ok) fit

theorem top_k (T : Tree m) (top : Top c [] Q) (bound : T.Within c R Q.length)
    (fit : Fits (Feasible c R) (fun _ => Q) k n) :
    Fits (Feasible c R) T.path k n := by
  have same : OpenRow c R [] c = Feasible c R := by
    funext x
    simp [OpenRow,Agree]
  have b : Within T c R [] c Q.length := fun x hx => bound x hx.1
  rw [← same] at fit ⊢
  exact top_k_after T top b fit

theorem prefix_top (c : Row m) (order : List (Fin m)) (d : Nat)
    (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i)) :
    Top c [] (order.take d) := by
  refine ⟨(List.take_sublist d order).nodup (perm.symm.nodup (List.nodup_finRange m)),by simp,?_⟩
  intro j hj i _ missing
  have mem := perm.mem_iff.mpr (List.mem_finRange i)
  rw [← List.take_append_drop d order] at mem
  exact sorted.rel_of_mem_take_of_mem_drop hj ((List.mem_append.mp mem).resolve_left missing)

#print axioms top_k_after
#print axioms top_k
#print axioms prefix_top

end Transfers.Balance
