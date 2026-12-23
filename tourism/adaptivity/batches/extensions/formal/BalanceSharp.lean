import BalanceNormalize

/-!
# A strict improvement at every proper partial sum

When there is a feasible row completely off the two lists, and the
reserved capacity is R−1, transposing a larger queried column with the
reserved one increases every proper positive partial sum by exactly one.
-/
namespace Transfers.Balance
open scoped Classical
variable {m R k n : Nat} {c x y z : Row m} {H : List (Fin m)} {b i : Fin m}

theorem point_ok (cap : R ≤ c i) : Feasible c R (all_at i R) := by
  constructor
  · intro j
    by_cases eq : j = i
    · simpa [all_at,eq] using cap
    simp [all_at,eq]
  have outside (j) (hj : j ∈ (List.finRange m).filter (fun k => !decide (k ∈ [i]))) :
      all_at i R j = 0 := by
    simp at hj
    simp [all_at,hj]
  rw [total_eq_partial_add (show [i].Nodup by simp),List.map_congr_left (g := fun _ => 0) outside]
  simp [all_at,List.map_const',List.sum_replicate_nat]

private theorem swapped_agree (ne : b ≠ i) (mb : b ∉ H) (mi : i ∉ H)
    (same : Agree (i::H) x y) : Agree (b::H) (swap b i x) (swap b i y) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|inH
  · simpa [swap] using same _ List.mem_cons_self
  have jb : j ≠ b := fun eq => mb (eq ▸ inH)
  have ji : j ≠ i := fun eq => mi (eq ▸ inH)
  simpa [swap,ji,jb] using same j (List.mem_cons_of_mem i inH)

theorem gain_one (mass : c b + 1 = R) (big : R ≤ c i)
    (nd : (i::H).Nodup) (out : b ∉ i::H) (sp : Spare c R (i::H) b z)
    (positive : 0 < k) (more : More c R (i::H) k)
    (fit : Fits (Feasible c R) (fun _ => i::H) k n) :
    Fits (Feasible c R) (fun _ => b::H) k (n+1) := by
  have ne : b ≠ i := fun eq => out (eq.symm ▸ List.mem_cons_self)
  have mb : b ∉ H := fun h => out (List.mem_cons_of_mem _ h)
  have mi := (List.nodup_cons.mp nd).1
  have point := point_ok big
  obtain ⟨rows,boxes,unique,len,few,sub,ok,cover⟩ := fit
  by_cases empty : rows = []
  · rw [empty,List.length_nil] at len
    refine ⟨[all_at i R],[all_at i R],by simp,by simp; omega,positive,
      fun _ h => h,?_,?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact point
    exact fun x hx => ⟨x,hx,refl _ _⟩
  obtain ⟨w,hw,away⟩ := more boxes few
  have fresh : w ∉ rows := by
    intro mem
    obtain ⟨j,hj,same⟩ := cover w mem
    exact away j hj same
  obtain ⟨f,norm⟩ := normalize (P := fun x => x ∈ rows) mass nd out
    List.mem_cons_self sp ok (List.exists_mem_of_ne_nil _ empty) ⟨w,hw,fresh⟩
  let u := fun x => swap b i (f x)
  have valid (x) (hx : x ∈ rows) : Feasible c R (u x) :=
    swap_ok ne (by omega) (norm.ok x hx)
      (small_elsewhere (Nat.le_of_eq mass.symm) (norm.ok x hx) (norm.avoids x hx))
  have inject (x y) (hx : x ∈ rows) (hy : y ∈ rows) (same : u x = u y) : x = y := by
    apply norm.inj x y hx hy
    have h := congrArg (swap b i) same
    simpa only [u,self_inverse ne] using h
  have same (x y) (hx : x ∈ rows) (hy : y ∈ rows) (agree : Agree (i::H) x y) :
      Agree (b::H) (u x) (u y) := swapped_agree ne mb mi (norm.same x y hx hy agree)
  have missing : all_at i R ∉ rows.map u := by
    intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    have h := congrFun eq i
    simp only [u,swap,Ne.symm ne,all_at,↓reduceIte] at h
    have := (norm.ok x hx).1 b
    omega
  have newnd : (rows.map u).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hx hy diff eq => diff (inject _ _ hx hy eq)) unique
  refine ⟨all_at i R :: rows.map u,boxes.map u,List.nodup_cons.mpr ⟨missing,newnd⟩,
    by simpa using len,by simpa using few,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (sub hy))
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact point
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact valid y hy
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  · obtain ⟨a,ha,zero⟩ := norm.zero
    obtain ⟨t,ht,answer⟩ := cover a ha
    refine ⟨u t,List.mem_map_of_mem ht,trans (same t a (sub ht) ha answer) ?_⟩
    apply trans (sym (swapped_agree ne mb mi zero))
    intro j hj
    rcases List.mem_cons.mp hj with rfl|inH
    · simp [swap,all_at,ne,sp.away i List.mem_cons_self]
    have jb : j ≠ b := fun eq => mb (eq ▸ inH)
    have ji : j ≠ i := fun eq => mi (eq ▸ inH)
    simp [swap,all_at,jb,ji,sp.away j (List.mem_cons_of_mem i inH)]
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,ht,answer⟩ := cover a ha
  exact ⟨u t,List.mem_map_of_mem ht,same t a (sub ht) ha answer⟩

/-- Exactly one more input fits, expressed without choosing an enumeration
of the feasible set or sorting any vector. -/
theorem exact_shift (mass : c b + 1 = R) (big : R ≤ c i)
    (nd : (i::H).Nodup) (out : b ∉ i::H) (sp : Spare c R (i::H) b z)
    (positive : 0 < k) (more : More c R (i::H) k) :
    Fits (Feasible c R) (fun _ => b::H) k (n+1) ↔
      Fits (Feasible c R) (fun _ => i::H) k n := by
  have ne : b ≠ i := by simp at out; exact out.1
  have mb : b ∉ H := fun h => out (List.mem_cons_of_mem _ h)
  refine ⟨?_,gain_one mass big nd out sp positive more⟩
  intro fit
  exact lose_one ne mb (List.nodup_cons.mp nd).1 (by omega) (by omega) fit

#print axioms gain_one
#print axioms exact_shift
end Transfers.Balance
