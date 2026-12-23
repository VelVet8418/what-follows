import RouteBoard

/-!
# Clipping capacities at a fixed row total

For any second rank k choose a leading k-set E, with b its smallest
capacity. No feasible first entry can exceed R. In a second-row
witness, a capacity deficit of R or more can never improve on E.
-/
namespace Transfers.Capacity

variable {m R b k : Nat} {c x y : Row m} {E W : List (Fin m)}

def trim (R b w : Nat) : Nat :=
  max (min R w) (min (w - (b - 2*R)) (min b (2*R) + R))

def clip (R b : Nat) (c : Row m) : Row m := fun i => trim R b (c i)

theorem bounds (R b w : Nat) :
    min R w ≤ trim R b w ∧ trim R b w ≤ w ∧ trim R b w ≤ min b (2*R) + R := by
  unfold trim
  omega

theorem ordered {w z : Nat} (h : w ≤ z) : trim R b w ≤ trim R b z := by
  unfold trim
  omega

theorem pivot (R b : Nat) : trim R b b = min b (2*R) := by
  unfold trim
  omega

theorem upper_gap (R b w : Nat) :
    min R (trim R b w - min b (2*R)) = min R (w - b) := by
  unfold trim
  omega

theorem lower_gap (R b w : Nat) :
    min R (min b (2*R) - trim R b w) = min R (b - w) := by
  unfold trim
  omega

theorem feasible (b : Nat) : Feasible (clip R b c) R x ↔ Feasible c R x := by
  constructor
  · intro h
    exact ⟨fun i => Nat.le_trans (h.1 i) (bounds R b (c i)).2.1,h.2⟩
  intro h
  refine ⟨fun i => Nat.le_trans ?_ (bounds R b (c i)).1,h.2⟩
  have le : x i ≤ total x := by
    simpa using Batch.subtotal_le (E := [i]) (by simp) x
  exact Nat.le_min.mpr ⟨Nat.le_trans le (Nat.le_of_eq h.2),h.1 i⟩

structure Leading (c : Row m) (k b : Nat) (E : List (Fin m)) : Prop where
  nd : E.Nodup
  len : E.length = k
  hi : ∀ i ∈ E, b ≤ c i
  lo : ∀ i, i ∉ E → c i ≤ b

theorem Leading.clipped (h : Leading c k b E) (R : Nat) :
    Leading (clip R b c) k (min b (2*R)) E := by
  refine ⟨h.nd,h.len,?_,?_⟩
  · intro i hi
    rw [← pivot R b]
    exact ordered (h.hi i hi)
  intro i hi
  rw [← pivot R b]
  exact ordered (h.lo i hi)

def up (c : Row m) (b : Nat) : Row m := fun i => c i - b
def down (c : Row m) (b : Nat) : Row m := fun i => b - c i

theorem capped_add {a d e f : Nat} (ha : min R a = min R d) (hb : min R e = min R f) :
    min R (a + e) = min R (d + f) := by omega

theorem capped_mass (eq : ∀ i, min R (x i) = min R (y i)) (W : List (Fin m)) :
    min R (W.map x).sum = min R (W.map y).sum := by
  induction W with
  | nil => rfl
  | cons i W ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact capped_add (eq i) ih

theorem split_mass (c : Row m) (b : Nat) (W : List (Fin m)) :
    (W.map c).sum + (W.map (down c b)).sum = W.length * b + (W.map (up c b)).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold down up at *
    omega

/-- The deficit of any k-set W is the excess omitted, the shortfall
included and the first-row mass spent on W. L is the complement of W. -/
theorem deficit {L : List (Fin m)} (h : Leading c k b E)
    (hx : Feasible c R x) (len : W.length = k)
    (parts : ∀ y : Row m, (L.map y).sum + (W.map y).sum = total y) :
    (W.map (other c x)).sum + ((L.map (up c b)).sum + (W.map (down c b)).sum +
      (W.map x).sum) = (E.map c).sum := by
  have zero : (E.map (down c b)).sum = 0 := by
    have z := Gap.mass_const (U := E) (x := down c b) (a := 0)
      (fun i hi => Nat.sub_eq_zero_of_le (h.hi i hi))
    simpa using z
  have all := Batch.total_supported (x := up c b) h.nd
    (fun i hi => Nat.sub_eq_zero_of_le (h.lo i hi))
  have cover := parts (up c b)
  have he := split_mass c b E
  have hw := split_mass c b W
  rw [h.len] at he
  rw [len] at hw
  have := mass_other_sum (U := W) (fun i _ => hx.1 i)
  omega

theorem same_deficit (h : Leading c k b E) (hx : Feasible c R x)
    (nd : W.Nodup) (len : W.length = k) :
    min R ((E.map c).sum - (W.map (other c x)).sum) =
      min R ((E.map (clip R b c)).sum - (W.map (other (clip R b c) x)).sum) := by
  obtain ⟨L,_,_,_,parts⟩ := OrderedGap.complement (List.nodup_finRange m) nd
    (fun i _ => List.mem_finRange i)
  have d := deficit h hx len parts
  have d' := deficit (h.clipped R) ((feasible b).mpr hx) len parts
  have high := capped_mass (x := up (clip R b c) (min b (2*R))) (y := up c b)
    (fun i => upper_gap R b (c i)) L
  have low := capped_mass (x := down (clip R b c) (min b (2*R))) (y := down c b)
    (fun i => lower_gap R b (c i)) W
  have hit := capped_add (capped_add high low) (rfl : min R (W.map x).sum = _)
  omega

#print axioms feasible
#print axioms same_deficit

end Transfers.Capacity
