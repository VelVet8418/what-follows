import BalancePrice
import BalanceFamily

/-!
# Exact shift on the rank (2,p) family

The spare-row hypothesis holds precisely when a large column is unasked
or there are at least R unit columns. This removes a feasibility hypothesis
from the exact-cost theorem for all budgets below p.
-/
namespace Transfers.Balance
variable {m R : Nat} {H Q : List (Fin m)} {c : Row m} {b : Fin m}

theorem off_length (nd : Q.Nodup) :
    Q.length + ((List.finRange m).filter (fun j => !decide (j ∈ Q))).length = m := by
  have h := total_eq_partial_add nd (fun _ => 1)
  simpa [total,List.map_const',List.sum_replicate_nat] using h.symm

theorem Example.spare_iff (ex : Example c R H b) (nd : Q.Nodup) (sub : Q ⊆ H) :
    (∃ z, Spare c R Q b z) ↔ Q.length < H.length ∨ R+Q.length+1 ≤ m := by
  let rest := (List.finRange m).filter (fun j => !decide (j ∈ b::Q))
  have out : b ∉ Q := fun h => ex.outside (sub h)
  have unique := List.nodup_cons.mpr ⟨out,nd⟩
  have size : (b::Q).length + rest.length = m := off_length unique
  rw [List.length_cons] at size
  have off (j) (hj : j ∈ rest) : j ≠ b ∧ j ∉ Q := by simpa [rest] using hj
  have mass := ex.three
  constructor
  · rintro ⟨z,sp⟩
    by_cases lt : Q.length < H.length
    · exact Or.inl lt
    have reverse : H ⊆ Q := by
      intro j hj
      apply Classical.byContradiction
      intro miss
      have := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hj,sub⟩)
      rw [List.length_cons] at this
      omega
    have small (j) (hj : j ∈ rest) : z j ≤ 1 := by
      have h := off j hj
      exact Nat.le_trans (sp.ok.1 j) (Nat.le_of_eq
        (ex.small j (fun hh => h.2 (reverse hh)) h.1))
    have upper (L : List (Fin m)) (inside : L ⊆ rest) : (L.map z).sum ≤ L.length := by
      induction L with
      | nil => simp
      | cons j L ih =>
        have := small j (inside List.mem_cons_self)
        have := ih (fun _ h => inside (List.mem_cons_of_mem _ h))
        rw [List.map_cons,List.sum_cons,List.length_cons]
        omega
    have enough := upper rest (fun _ h => h)
    have tot : total z = ((b::Q).map z).sum + (rest.map z).sum :=
      total_eq_partial_add unique z
    rw [sp.ok.2,List.map_cons,List.sum_cons,sp.none,
      List.map_congr_left (g := fun _ => 0) sp.away] at tot
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add] at tot
    exact Or.inr (by omega)
  rintro (lt | many)
  · have miss : ∃ j ∈ H, j ∉ Q := by
      apply Classical.byContradiction
      intro none
      have sub' : H ⊆ Q := fun {_} h => Classical.byContradiction fun e => none ⟨_,h,e⟩
      exact Nat.not_le_of_gt lt (ex.nd.length_le_of_subset sub')
    obtain ⟨j,hj,free⟩ := miss
    have ne : b ≠ j := fun e => ex.outside (e.symm ▸ hj)
    have := ex.large j hj
    refine ⟨all_at j R,point_ok (by omega),by simp [all_at,ne],?_⟩
    intro t ht
    have ne : t ≠ j := fun eq => free (eq ▸ ht)
    simp [all_at,ne]
  let W := rest.take R
  let z : Row m := fun j => if j ∈ W then 1 else 0
  have len : W.length = R := List.length_take_of_le (by omega)
  have distinct : W.Nodup := (List.take_sublist R rest).nodup
    (List.filter_sublist.nodup (List.nodup_finRange m))
  have apart (j) (h : j ∈ W) := off j (List.mem_of_mem_take h)
  have empty (j) (h : j ∉ W) : z j = 0 := by simp [z,h]
  refine ⟨z,⟨?_,?_⟩,empty b (fun h => (apart b h).1 rfl),
    fun j hj => empty j (fun h => (apart j h).2 hj)⟩
  · intro j
    by_cases mem : j ∈ W
    · simp only [z,mem,↓reduceIte]
      by_cases h : j ∈ H
      · have := ex.large j h
        omega
      rw [ex.small j h (apart j mem).1]
      exact Nat.le_refl _
    simp [z,mem]
  rw [Compact.supported distinct empty]
  have one (j) (h : j ∈ W) : z j = 1 := by simp [z,h]
  rw [List.map_congr_left (g := fun _ => 1) one]
  simp [List.map_const',List.sum_replicate_nat,len]

theorem Example.price (ex : Example c R H b)
    (order : List (Fin m)) (perm : order.Perm (List.finRange m))
    (sorted : order.Pairwise (fun i j => c j ≤ c i))
    (a : Nat) (budget : a < H.length) (room : a+1 < H.length ∨ R+H.length+1 ≤ m) :
    let f := decidePeak c R H
    let Q := order.take (a+1)
    ∃ A : Tree m, A.Solves c R f ∧ (∀ x, A.path x = b::order.take a) ∧ A.Within c R (a+1) ∧
      (∀ T : Tree m, T.Solves c R f → T.Within c R (a+1) →
        ∀ k n, Fits (Feasible c R) A.path k n → Fits (Feasible c R) T.path k n) ∧
      ∀ k n, Fits (Feasible c R) (fun _ => Q) k n ↔
        Fits (Feasible c R) A.path k (n + charge c R Q k) := by
  dsimp only
  obtain ⟨i,front,lt,high,len,mem⟩ := ex.front order perm sorted a budget
  let W := i::order.take a
  have length : W.length = a+1 := by simp [W,len]
  have sub : W ⊆ H := by
    intro j hj
    apply (ex.split_capacity j).mpr
    rcases List.mem_cons.mp hj with rfl|h
    · exact lt
    exact high j h
  obtain ⟨z,sp⟩ := (ex.spare_iff front.nd sub).mpr (by change W.length < _ ∨ R + W.length + 1 ≤ _; omega)
  have big : R ≤ c i := by have := ex.middle; omega
  obtain ⟨A,ok,paths,depth,opt,price⟩ := exact_price ex.middle big
    (prefix_top c order a perm sorted) high front ex.mixed (ex.enough List.mem_cons_self) sp
  rw [show (i::order.take a).length = a+1 from length] at depth opt
  refine ⟨A,ok,paths,depth,opt,?_⟩
  intro k n
  have same (x y : Row m) : Agree (i::order.take a) x y ↔ Agree (order.take (a+1)) x y :=
    ⟨fun h j hj => h j ((mem _).mpr hj),fun h j hj => h j ((mem _).mp hj)⟩
  have more : More c R (i::order.take a) k ↔ More c R (order.take (a+1)) k := by
    simp only [More,same]
  have eq : charge c R (i::order.take a) k = charge c R (order.take (a+1)) k := by
    by_cases h : More c R (i::order.take a) k
    · simp [charge,h,more.mp h]
    have h' : ¬ More c R (order.take (a+1)) k := fun e => h (more.mpr e)
    simp [charge,h,h']
  have result := price k n
  rw [eq] at result
  simpa only [Fits,same] using result

#print axioms Example.spare_iff
#print axioms Example.price
end Transfers.Balance
