import TotalLetters
import GatesExact

/-!
# Four costs for the rank-two family at the row total

The number of unit columns can be smaller than the second rank.
At t = k - a the loss is already a, with just 2k + 1 columns if q = a
and k ≥ 3. All thresholds in this file are inclusive before conversion
to the strict caps of voteN.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {c : Row m} {w : List (Fin m)} {k a q t : Nat}

theorem Family.exact_costs (f : Family m) :
    Gates.Exact f.c 8 f.vote (f.active ++ f.L) f.depth f.price f.cost := by
  refine ⟨⟨f.tree_upper,fun _ ok => Family.tree_lower ok⟩,
          ⟨f.batch_upper,fun _ ok => Family.batch_lower ok⟩,
          ⟨fun _ works => Family.fixed_lower works,f.active,f.fixed,f.lenA⟩,?_,?_⟩
  · rw [← f.lenA,List.take_left]
    exact f.fixed
  intro n works
  have h := Family.fixed_lower works
  rw [List.length_take] at h
  omega

/-- There are a sevens and k-a threes. -/
def blocks (k a q t : Nat) :=
  List.replicate a 7 ++ (6 :: (List.replicate (k-a) 3 ++
    (List.replicate q 2 ++ List.replicate t 1)))

def threshold (k a : Nat) := 7 * k - 4 * (k-a) - 1

private theorem split_block {n v : Nat} {rest : List Nat}
    (eq : w.map c = List.replicate n v ++ rest) :
    ∃ U V, w = U ++ V ∧ U.length = n ∧ (∀ i ∈ U, c i = v) ∧ V.map c = rest := by
  have x : (w.take n).map c = List.replicate n v := by
    rw [List.map_take,eq]
    simp
  have len : (w.take n).length = n := by
    simpa using congrArg List.length x
  refine ⟨_,_,(List.take_append_drop n w).symm,len,
    List.map_eq_replicate_iff.mp (by rw [len,x]),?_⟩
  rw [List.map_drop,eq]
  simp

/-- Exact prices for all positive numbers of unit columns. With one
three and one unit, the optimal two-batch strategy has no loss. -/
theorem from_blocks (loss : 1 ≤ a) (small : 2 * a ≤ k) (wide : a ≤ q)
    (units : 1 ≤ t)
    (perm : w.Perm (List.finRange m)) (eq : w.map c = blocks k a q t) :
    Gates.Exact c 8 (voteN c 2 k 7 (↑(threshold k a) - 1)) w
      (q + 1 + (k-a))
      (if k-a = 1 ∧ t = 1 then q + 1 + (k-a)
       else min (q + 1 + k) (max (q + 1 + (k-a)) (q + 1 + a + t))) (q + 1 + k) := by
  unfold blocks at eq
  obtain ⟨A,W,split,na,ca,next⟩ := split_block eq
  cases W with
  | nil => contradiction
  | cons b V =>
    obtain ⟨cb,rest⟩ := List.cons.inj next
    obtain ⟨Z,Y,cut,nz,cz,last⟩ := split_block rest
    obtain ⟨O,L,tail,no,co,cl⟩ := split_block last
    have nl : L.length = t := by simpa using congrArg List.length cl
    have full : A ++ [b] ++ Z ++ O ++ L = w := by
      rw [split,cut,tail]
      simp [List.append_assoc]
    let f : Family m := ⟨c,A,b,Z,O,L,by omega,by omega,by omega,by omega,
      by rw [full]; exact perm,ca,cb,cz,co,List.map_eq_replicate_iff.mp (by rw [nl,cl])⟩
    have cert := f.exact_costs
    have rank : f.k = k := by change A.length + Z.length = k; omega
    have margin : f.V = threshold k a := by
      change 7*A.length + 3*Z.length - 1 = 7*k - 4*(k-a) - 1
      omega
    have depth : f.depth = q + 1 + (k-a) := by change O.length + 1 + Z.length = _; omega
    have cost : f.cost = q + 1 + k := by change f.depth + A.length = _; omega
    have other : f.shortCost = q + 1 + a + t := by
      change O.length + 1 + A.length + L.length = _
      omega
    have order : f.active ++ f.L = w := full
    rw [Family.vote,rank,margin,order,Family.price,depth,cost,other] at cert
    have ez : f.Z.length = k-a := nz
    have el : f.L.length = t := nl
    rw [ez,el] at cert
    exact cert

/-- Once t reaches k - a, the optimal two-batch list costs as much as
the fixed list. In particular this covers t = k in the original family. -/
theorem saturated (loss : 1 ≤ a) (small : 2 * a ≤ k) (wide : a ≤ q)
    (units : k-a ≤ t) (room : 2 ≤ t)
    (perm : w.Perm (List.finRange m)) (eq : w.map c = blocks k a q t) :
    Gates.Exact c 8 (voteN c 2 k 7 (↑(threshold k a) - 1)) w
      (q + 1 + (k-a)) (q + 1 + k) (q + 1 + k) := by
  have cert := from_blocks loss small wide (by omega) perm eq
  rw [ite_eq_right (by omega),Nat.min_eq_left (by omega)] at cert
  exact cert

private theorem vector_of_length (l : List Nat) (len : l.length = m) :
    ∃ c : Row m, (List.finRange m).map c = l := by
  subst m
  refine ⟨l.get,?_⟩
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_map,List.getElem_finRange,List.get_eq_getElem]
  rfl

/-- Prescribe any positive loss up to k/2. Both row totals are positive. -/
theorem realize (rank : 3 ≤ k) (loss : 1 ≤ a) (small : 2 * a ≤ k) (room : 2*k + 1 ≤ m) :
    ∃ c : Row m, (List.finRange m).map c = blocks k a (m + a - 2*k - 1) (k-a) ∧
      (∀ i, 0 < c i) ∧ 8 < total c ∧
      Gates.Exact c 8 (voteN c 2 k 7 (↑(threshold k a) - 1)) (List.finRange m)
        (m-k) (m-k+a) (m-k+a) := by
  let q := m + a - 2*k - 1
  have len : (blocks k a q (k-a)).length = m := by simp [blocks,q]; omega
  obtain ⟨c,eq⟩ := vector_of_length _ len
  refine ⟨c,eq,?_,?_,?_⟩
  · intro i
    have mem : c i ∈ blocks k a q (k-a) := eq ▸ List.mem_map_of_mem (List.mem_finRange i)
    simp only [blocks,List.mem_append,List.mem_cons,List.mem_replicate] at mem
    omega
  · unfold total
    rw [eq]
    simp [blocks,List.sum_replicate_nat]
    omega
  have h := saturated (q := q) loss small (by unfold q; omega)
    (Nat.le_refl (k-a)) (by omega) (List.Perm.refl _) eq
  rw [show q + 1 + (k-a) = m-k by unfold q; omega,
      show q + 1 + k = m-k+a by unfold q; omega] at h
  exact h

/-- A fully specified synthetic example at k = 4 and m = 9. -/
def nine : Row 9 := fun i => [7,7,6,3,3,2,2,1,1][i.val]'i.isLt

theorem nine_columns :
    Gates.Exact nine 8 (voteN nine 2 4 7 18) (List.finRange 9) 5 7 7 :=
  saturated (k := 4) (a := 2) (q := 2) (t := 2) (c := nine)
    (by decide) (by decide) (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide)

#print axioms Family.exact_costs
#print axioms from_blocks
#print axioms saturated
#print axioms realize
#print axioms nine_columns

end Transfers.ExactTotal
