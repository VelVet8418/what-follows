import BalanceDecision

/-!
# A sharp one-input bound

Replacing one query of capacity at least R by one of capacity R−1
can increase a sum of the k largest classes by at most one. The only
row that cannot be transposed puts all R units in the larger column.
-/
namespace Transfers.Balance
open scoped Classical
variable {m R k n : Nat} {c x : Row m} {H : List (Fin m)} {b i : Fin m}

def swap (b i : Fin m) (x : Row m) : Row m :=
  fun j => if j = b then x i else if j = i then x b else x j

theorem self_inverse (ne : b ≠ i) (x : Row m) :
    swap b i (swap b i x) = x := by
  funext j
  by_cases eq : j = b
  · simp [swap,eq,ne.symm]
  by_cases e : j = i
  · simp [swap,e,ne.symm]
  simp [swap,eq,e]

theorem swap_ok (ne : b ≠ i) (le : c b ≤ c i)
    (ok : Feasible c R x) (small : x i ≤ c b) : Feasible c R (swap b i x) := by
  constructor
  · intro j
    by_cases eq : j = b
    · simpa [swap,eq] using small
    by_cases e : j = i
    · simpa [swap,e,ne.symm] using Nat.le_trans (ok.1 b) le
    simpa [swap,eq,e] using ok.1 j
  have unique : [b,i].Nodup := by simp [ne]
  have other (k) (hk : k ∈ (List.finRange m).filter (fun k => !decide (k ∈ [b,i]))) :
      swap b i x k = x k := by
    simp at hk
    simp [swap,hk]
  rw [← ok.2,total_eq_partial_add unique,total_eq_partial_add unique x,
    List.map_congr_left other]
  simp [swap,ne.symm,Nat.add_comm]

def all_at (i : Fin m) (R : Nat) : Row m :=
  fun j => if j = i then R else 0

theorem small_elsewhere (mass : R ≤ c b + 1) (ok : Feasible c R x)
    (off : x ≠ all_at i R) : x i ≤ c b := by
  apply Nat.le_of_not_gt
  intro large
  apply off
  have le := total_eq_partial_add (show [i].Nodup by simp) x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at le
  have := ok.2
  funext j
  by_cases eq : j = i
  · simp only [all_at,eq,↓reduceIte]
    omega
  have low := total_eq_partial_add (show [j,i].Nodup by simp [eq]) x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at low
  simp only [all_at,eq,↓reduceIte]
  omega

/-- Threshold version of the one-row bound. -/
theorem lose_one (ne : b ≠ i) (mb : b ∉ H) (mi : i ∉ H)
    (le : c b ≤ c i) (mass : R ≤ c b + 1)
    (fit : Fits (Feasible c R) (fun _ => b::H) k n) :
    Fits (Feasible c R) (fun _ => i::H) k (n-1) := by
  obtain ⟨rows,boxes,nd,len,few,_,valid,cover⟩ := fit
  let rest := rows.erase (all_at i R)
  have sub : rest ⊆ rows := List.erase_subset
  have many : n-1 ≤ rest.length := by
    unfold rest
    by_cases mem : all_at i R ∈ rows
    · rw [List.length_erase_of_mem mem]
      omega
    rw [List.erase_of_not_mem mem]
    omega
  obtain ⟨names,short,inside,pick⟩ := representatives id (b::H) rest boxes
  refine ⟨rest.map (swap b i),names.map (swap b i),?_,by simpa using many,
    by simpa using Nat.le_trans short few,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nd.erase (all_at i R))
    intro a d _ _ diff eq
    apply diff
    have h := congrArg (swap b i) eq
    simpa only [self_inverse ne] using h
  · intro w hw
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (inside h)
  · intro w hw
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hw
    have ok := valid x (sub h)
    exact swap_ok ne le ok (small_elsewhere mass ok (nd.mem_erase_iff.mp h).1)
  intro w hw
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hw
  obtain ⟨z,hz,eq⟩ := cover x (sub h)
  obtain ⟨y,hy,agree⟩ := pick z hz x h eq
  refine ⟨_,List.mem_map_of_mem hy,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|inH
  · simpa [swap,ne.symm] using agree b List.mem_cons_self
  have jb : j ≠ b := fun e => mb (e ▸ inH)
  have ji : j ≠ i := fun e => mi (e ▸ inH)
  simpa [swap,jb,ji] using agree j (List.mem_cons_of_mem b inH)

/-- For a correct tree the best achievable concentration lies between
the unconstrained optimum and that optimum plus one, simultaneously
at every k. One and the same tree attains all the constrained minima. -/
theorem sandwich (ne : b ≠ i) (mass : R ≤ c b + 1)
    (top : Top c [] H) (high : ∀ j ∈ H, c b < c j)
    (plus : Top c [] (i::H)) (big : c b ≤ c i)
    {f : Row m → Bool} (mixed : ZeroMixed c R b f) (works : Sufficient c R f (b::H)) :
    ∃ A : Tree m, (∀ x, Feasible c R x → A.eval x = f x) ∧ (∀ x, A.path x = b::H) ∧
      (∀ T : Tree m, (∀ x, Feasible c R x → T.eval x = f x) → T.Within c R (b::H).length →
        ∀ k n, Fits (Feasible c R) A.path k n → Fits (Feasible c R) T.path k n) ∧
      ∀ k n, (Fits (Feasible c R) (fun _ => i::H) k n → Fits (Feasible c R) A.path k n) ∧
        (Fits (Feasible c R) A.path k n → Fits (Feasible c R) (fun _ => i::H) k (n-1)) := by
  obtain ⟨A,ok,paths,opt⟩ := optimum mass top high mixed works
  refine ⟨A,ok,paths,opt,?_⟩
  intro k n
  have len : A.Within c R (i::H).length := by
    intro x _
    simp [paths]
  refine ⟨top_k A plus len,?_⟩
  rw [show A.path = fun _ => b::H from funext paths]
  exact lose_one ne (fun h => Nat.lt_irrefl _ (high b h))
    (List.nodup_cons.mp plus.nd).1 big mass

#print axioms lose_one
#print axioms sandwich
end Transfers.Balance
