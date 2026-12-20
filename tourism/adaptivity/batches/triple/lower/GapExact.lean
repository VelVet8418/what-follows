import GapBatch
import GapPlan

/-!
# Exact costs at every common rank r at least three

For n = r - 1 the two costs are q+n+1 and q+2n+1. Every order whose
capacities form the five prescribed blocks is covered, including ties.
-/
namespace Transfers.Gap

variable {m : Nat}

/-- The last three minima coincide at f. -/
def Exact (c : Row m) (R : Nat) (v : Row m → Bool)
    (order : List (Fin m)) (d f : Nat) :=
  AdaptiveMinimum c R v d ∧ TwoBatchMinimum c R v f ∧
  Minimum c R v f ∧ PrefixMinimum c R v order f

theorem Board.exact_costs (s : Board m) :
    Exact s.c s.R s.answer (s.active ++ s.L) s.depth s.cost := by
  have fixed := s.fixed_upper
  have lower (q : List (Fin m)) (works : Sufficient s.c s.R s.answer q) :
      s.cost ≤ q.length := Board.batch_lower (two_batch_of_sufficient works)
  have upper := two_batch_of_sufficient fixed
  rw [s.lenActive] at upper
  refine ⟨⟨s.tree_upper,fun _ ok => Board.tree_lower ok⟩,
          ⟨upper,fun _ ok => Board.batch_lower ok⟩,
          ⟨lower,s.active,fixed,s.lenActive⟩,?_,?_⟩
  · rw [← s.lenActive,List.take_left]
    exact fixed
  · intro n works
    have h := lower _ works
    rw [List.length_take] at h
    omega

/-- The parameter n is one less than the common rank. -/
def blocks (n q t : Nat) :=
  List.replicate n (n + 4) ++ (List.replicate n (n + 3) ++
    (3 :: (List.replicate q 2 ++ List.replicate t 1)))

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
    (large : 2 ≤ n) (wide : n ≤ q) (long : n + 1 ≤ t)
    (perm : order.Perm (List.finRange m)) (eq : order.map c = blocks n q t) :
    Exact c (n * (n + 3) + 1) (voteN c (n + 1) (n + 1) (↑(n * (n + 3)))
      (↑(n * (n + 4) + 2))) order (q + n + 1) (q + 2 * n + 1) := by
  unfold blocks at eq
  obtain ⟨B,Z,shape,cb,rest⟩ := cut eq
  obtain ⟨A,W,za,ca,tail⟩ := cut rest
  cases W with
  | nil => simp at tail
  | cons g V =>
    rw [List.map_cons,List.cons.injEq] at tail
    obtain ⟨O,L,splitV,co,cl⟩ := cut tail.2
    have full : B ++ A ++ [g] ++ O ++ L = order := by
      rw [shape,za,splitV]
      simp [List.append_assoc]
    let s : Board m := ⟨n,B,A,g,O,L,c,large,(flat cb).1,(flat ca).1,
      by rw [(flat co).1]; exact wide,by rw [(flat cl).1]; exact long,
      by rw [full]; exact perm,(flat cb).2,(flat ca).2,tail.1,(flat co).2,(flat cl).2⟩
    have cert := s.exact_costs
    change Exact c _ _ (B ++ A ++ [g] ++ O ++ L)
      (O.length + n + 1) (O.length + 2 * n + 1) at cert
    rw [full,(flat co).1] at cert
    exact cert

/-- The common-rank family, in the notation r, q, t of the paper. -/
theorem equal_rank_gap {r q t : Nat} {c : Row m} {order : List (Fin m)}
    (rank : 3 ≤ r) (enough : r - 1 ≤ q) (units : r ≤ t)
    (perm : order.Perm (List.finRange m)) (eq : order.map c = blocks (r - 1) q t) :
    Exact c ((r - 1) * (r + 2) + 1)
      (voteN c r r (↑((r - 1) * (r + 2))) (↑((r - 1) * (r + 3) + 2)))
      order (q + r) (q + 2 * r - 1) := by
  have cert := from_blocks (n := r - 1) (by omega) enough (by omega) perm eq
  rw [show r - 1 + 3 = r + 2 by omega,show r - 1 + 4 = r + 3 by omega,
      show r - 1 + 1 = r by omega,show q + (r - 1) + 1 = q + r by omega,
      show q + 2 * (r - 1) + 1 = q + 2 * r - 1 by omega] at cert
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

/-- Every dimension at least 4r - 2 admits a loss of r - 1. -/
theorem every_dimension {r m : Nat} (rank : 3 ≤ r) (room : 4 * r - 2 ≤ m) :
    ∃ c : Row m, (List.finRange m).map c = blocks (r - 1) (m - 3 * r + 1) r ∧
      (∀ i, 0 < c i) ∧
      Exact c ((r - 1) * (r + 2) + 1)
        (voteN c r r (↑((r - 1) * (r + 2))) (↑((r - 1) * (r + 3) + 2)))
        (List.finRange m) (m - 2 * r + 1) (m - r) := by
  let q := m - 3 * r + 1
  have len : (blocks (r - 1) q r).length = m := by
    simp [blocks,q]
    omega
  obtain ⟨c,eq⟩ := vector_of_length _ len
  refine ⟨c,eq,?_,?_⟩
  · intro i
    have mem : c i ∈ blocks (r - 1) q r := eq ▸ List.mem_map_of_mem (List.mem_finRange i)
    simp only [blocks,List.mem_append,List.mem_cons,List.mem_replicate] at mem
    omega
  · have cert := equal_rank_gap rank (q := q) (by unfold q; omega) (Nat.le_refl _)
      (List.Perm.refl _) eq
    rw [show q + r = m - 2 * r + 1 by unfold q; omega,
        show q + 2 * r - 1 = m - r by unfold q; omega] at cert
    exact cert

def ten : Row 10 := fun i => [6,6,5,5,3,2,2,1,1,1][i.val]'i.isLt

/-- In particular, the first and second thresholds are 11 and 15. -/
theorem ten_columns :
    AdaptiveMinimum ten 11 (voteN ten 3 3 10 14) 5 ∧
    TwoBatchMinimum ten 11 (voteN ten 3 3 10 14) 7 ∧
    Minimum ten 11 (voteN ten 3 3 10 14) 7 ∧
    PrefixMinimum ten 11 (voteN ten 3 3 10 14) (List.finRange 10) 7 :=
  from_blocks (n := 2) (q := 2) (t := 3) (c := ten)
    (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide)

#print axioms Board.exact_costs
#print axioms from_blocks
#print axioms equal_rank_gap
#print axioms every_dimension
#print axioms ten_columns

end Transfers.Gap
