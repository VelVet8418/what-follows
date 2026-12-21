import GatesBatch
import GatesFixed
import GatesLetters
import GatesTree

/-!
# The four exact costs for two gates

The batch optimum varies with the number of unit columns.
The fixed and ordered optima coincide throughout this family.
-/

namespace Transfers.Gates

variable {m : Nat}

def Exact (c : Row m) (R : Nat) (v : Row m → Bool)
    (order : List (Fin m)) (d b f : Nat) :=
  AdaptiveMinimum c R v d ∧ TwoBatchMinimum c R v b ∧
  Minimum c R v f ∧ PrefixMinimum c R v order f

theorem Board.exact_costs (s : Board m) :
    Exact s.c s.R s.answer (s.active ++ s.L) s.depth s.price s.cost := by
  have fixed := s.fixed_upper
  refine ⟨⟨s.tree_upper,fun _ ok => Board.tree_lower ok⟩,
          ⟨s.batch_upper,fun _ ok => Board.batch_lower ok⟩,
          ⟨fun _ works => Board.fixed_lower works,s.active,fixed,s.lenActive⟩,?_,?_⟩
  · rw [← s.lenActive,List.take_left]
    exact fixed
  intro n works
  have h := Board.fixed_lower works
  rw [List.length_take] at h
  omega

/-- The parameter n is one less than the common rank. -/
def blocks (n q t : Nat) :=
  List.replicate (n - 1) (n + 4) ++ (List.replicate n (n + 3) ++
    (List.replicate 2 3 ++ (List.replicate q 2 ++ List.replicate t 1)))

private theorem cut {c : Row m} {w : List (Fin m)} {u v : List Nat}
    (eq : w.map c = u ++ v) :
    ∃ P Q, w = P ++ Q ∧ P.map c = u ∧ Q.map c = v := by
  exact ⟨w.take u.length,w.drop u.length,(List.take_append_drop _ _).symm,
    by rw [List.map_take,eq,List.take_left],by rw [List.map_drop,eq,List.drop_left]⟩

private theorem flat {c : Row m} {w : List (Fin m)} {n a : Nat}
    (eq : w.map c = List.replicate n a) :
    w.length = n ∧ ∀ i ∈ w, c i = a := by
  have len := congrArg List.length eq
  rw [List.length_map,List.length_replicate] at len
  exact ⟨len,List.map_eq_replicate_iff.mp (by rw [len,eq])⟩

theorem from_blocks {n q t : Nat} {c : Row m} {order : List (Fin m)}
    (large : 2 ≤ n) (wide : n ≤ q) (units : 1 ≤ t)
    (perm : order.Perm (List.finRange m)) (eq : order.map c = blocks n q t) :
    Exact c (n * (n + 3) + 1) (voteN c (n + 1) (n + 1) (↑(n * (n + 3)))
      (↑(n * (n + 3) + 1))) order (q + n + 1) (q + n + 1 + min n t) (q + n + 1 + n) := by
  unfold blocks at eq
  obtain ⟨B,Z,shape,cb,rest⟩ := cut eq
  obtain ⟨A,W,za,ca,tail⟩ := cut rest
  obtain ⟨G,V,wg,cg,small⟩ := cut tail
  obtain ⟨O,L,splitV,co,cl⟩ := cut small
  have full : B ++ A ++ G ++ O ++ L = order := by
    rw [shape,za,wg,splitV]
    simp [List.append_assoc]
  let s : Board m := ⟨n,B,A,G,O,L,c,large,(flat cb).1,(flat ca).1,(flat cg).1,
    by rw [(flat co).1]; exact wide,by rw [(flat cl).1]; exact units,
    by rw [full]; exact perm,(flat cb).2,(flat ca).2,(flat cg).2,(flat co).2,(flat cl).2⟩
  have cert := s.exact_costs
  change Exact c _ _ (B ++ A ++ G ++ O ++ L)
    (O.length + n + 1) (O.length + n + 1 + min n L.length) (O.length + n + 1 + n) at cert
  rw [full,(flat co).1,(flat cl).1] at cert
  exact cert

/-- The four optima for every allowed order of the capacity blocks. -/
theorem equal_rank_gap {r q t : Nat} {c : Row m} {order : List (Fin m)}
    (rank : 3 ≤ r) (enough : r - 1 ≤ q) (units : 1 ≤ t)
    (perm : order.Perm (List.finRange m)) (eq : order.map c = blocks (r - 1) q t) :
    Exact c ((r - 1) * (r + 2) + 1)
      (voteN c r r (↑((r - 1) * (r + 2))) (↑((r - 1) * (r + 2) + 1)))
      order (q + r) (q + r + min (r - 1) t) (q + 2 * r - 1) := by
  have cert := from_blocks (n := r - 1) (by omega) enough units perm eq
  rw [show r - 1 + 3 = r + 2 by omega,show r - 1 + 1 = r by omega,
      show q + (r - 1) + 1 = q + r by omega,
      show q + r + (r - 1) = q + 2 * r - 1 by omega] at cert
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

/-- At a specified dimension, realize an exact loss e by using e unit
columns. Different losses at the same dimension may use different totals
in the second row. -/
theorem every_loss {r e : Nat} (rank : 3 ≤ r) (positive : 1 ≤ e) (bound : e ≤ r - 1)
    (room : 3 * r - 2 + e ≤ m) :
    ∃ c : Row m, (List.finRange m).map c = blocks (r - 1) (m - 2 * r + 1 - e) e ∧
      (∀ i, 0 < c i) ∧
      Exact c ((r - 1) * (r + 2) + 1)
        (voteN c r r (↑((r - 1) * (r + 2))) (↑((r - 1) * (r + 2) + 1)))
        (List.finRange m) (m - r + 1 - e) (m - r + 1) (m - e) := by
  let q := m - 2 * r + 1 - e
  have len : (blocks (r - 1) q e).length = m := by
    simp [blocks,q]
    omega
  obtain ⟨c,eq⟩ := vector_of_length _ len
  refine ⟨c,eq,?_,?_⟩
  · intro i
    have mem : c i ∈ blocks (r - 1) q e := eq ▸ List.mem_map_of_mem (List.mem_finRange i)
    simp only [blocks,List.mem_append,List.mem_replicate] at mem
    omega
  have cert := equal_rank_gap rank (q := q) (by unfold q; omega) positive
    (List.Perm.refl _) eq
  rw [Nat.min_eq_right bound,show q + r + e = m - r + 1 by unfold q; omega,
      show q + r = m - r + 1 - e by unfold q; omega,
      show q + 2 * r - 1 = m - e by unfold q; omega] at cert
  exact cert

/-- Each dimension from 4r - 3 on permits a loss of r - 1. -/
theorem every_dimension {r : Nat} (rank : 3 ≤ r) (room : 4 * r - 3 ≤ m) :
    ∃ c : Row m, (List.finRange m).map c = blocks (r - 1) (m - 3 * r + 2) (r - 1) ∧
      (∀ i, 0 < c i) ∧
      Exact c ((r - 1) * (r + 2) + 1)
        (voteN c r r (↑((r - 1) * (r + 2))) (↑((r - 1) * (r + 2) + 1)))
        (List.finRange m) (m - 2 * r + 2) (m - r + 1) (m - r + 1) := by
  have h := every_loss (m := m) rank (e := r - 1) (by omega) (Nat.le_refl _) (by omega)
  rw [show m - 2 * r + 1 - (r - 1) = m - 3 * r + 2 by omega,
    show m - r + 1 - (r - 1) = m - 2 * r + 2 by omega,
    show m - (r - 1) = m - r + 1 by omega] at h
  exact h

#print axioms Board.exact_costs
#print axioms from_blocks
#print axioms equal_rank_gap
#print axioms every_loss
#print axioms every_dimension

end Transfers.Gates
