import GapExact
import RouteBatch
import RouteForest

/-!
# The conditional ordered-route theorem

The ranks are s+1 and k. There is no condition equating them.
The depth and the common last three minima differ by k minus
the number of columns of capacity three.
-/
namespace Transfers.OrderedGap.Board
variable {m : Nat} {d : Board m}

private theorem flat {c : Row m} {P : List (Fin m)} {n : Nat}
    (eq : ∀ i ∈ P, c i = n) : P.Pairwise (fun a b => c b ≤ c a) := by
  induction P with
  | nil => exact .nil
  | cons i P ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (fun a h => eq a (List.mem_cons_of_mem i h))⟩
    intro a h
    simp [eq i List.mem_cons_self,eq a (List.mem_cons_of_mem i h)]

theorem decreasing (d : Board m) :
    (d.active ++ d.L).Pairwise (fun a b => d.c b ≤ d.c a) := by
  have c : d.core.Pairwise (fun a b => d.c b ≤ d.c a) := by
    refine List.pairwise_append.mpr ⟨d.sorted,flat d.cz,?_⟩
    intro i hi j hj
    have := d.high i hi
    rw [d.cz j hj]
    omega
  have a : d.active.Pairwise (fun a b => d.c b ≤ d.c a) := by
    refine List.pairwise_append.mpr ⟨c,flat d.co,?_⟩
    intro i hi j hj
    have := d.cent hi
    rw [d.co j hj]
    omega
  refine List.pairwise_append.mpr ⟨a,flat d.cl,?_⟩
  intro i _ j hj
  rw [d.cl j hj]
  exact d.pos i

theorem exact_of_scan {t : Tree m} (cover : d.Coverage) (scan : d.Scans t) :
    Gap.Exact d.c d.R d.vote (d.active ++ d.L) d.depth d.cost := by
  have fixed := d.fixed_upper
  have lower (q : List (Fin m)) (works : Sufficient d.c d.R d.vote q) :
      d.cost ≤ q.length := batch_lower cover (two_batch_of_sufficient works)
  have upper := two_batch_of_sufficient fixed
  rw [d.lenActive] at upper
  have batch := fun n (ok : TwoBatchAtMost d.c d.R d.vote n) => batch_lower cover ok
  obtain ⟨P,r,prim,_⟩ := cover
  refine ⟨⟨tree_upper scan,fun _ ok => tree_lower r prim ok⟩,
    ⟨upper,batch⟩,⟨lower,d.active,fixed,d.lenActive⟩,?_,?_⟩
  · rw [← d.lenActive,List.take_left]
    exact fixed
  · intro n works
    have h := lower _ works
    rw [List.length_take] at h
    omega

/-- An ordered forest certificate gives all four minima. -/
theorem exact_costs {f : Forest m} (cover : d.Coverage) (code : d.Encodes f) :
    Gap.Exact d.c (d.S + 1) (voteN d.c (d.s + 1) d.k (↑d.S) ((↑d.V : Int) - 1))
      (d.active ++ d.L) (d.O.length + d.s + d.Z.length) (d.O.length + d.s + d.k) :=
  exact_of_scan cover code.scans

#print axioms decreasing
#print axioms exact_of_scan
#print axioms exact_costs

end Transfers.OrderedGap.Board
