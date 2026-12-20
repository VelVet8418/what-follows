import DimForced

/-!
# The size of the equal-capacity class
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


def level (c : Row m) (w : Fin m) (Q : List (Fin m)) :=
  Q.filter (fun a => decide (c a = c w))

def unequal (c : Row m) (w : Fin m) (Q : List (Fin m)) :=
  Q.filter (fun a => !decide (c a = c w))

@[simp] theorem mem_level : a ∈ level c w Q ↔ a ∈ Q ∧ c a = c w := by simp [level]
@[simp] theorem mem_unequal : a ∈ unequal c w Q ↔ a ∈ Q ∧ c a ≠ c w := by simp [unequal]

theorem level_nd (c : Row m) (w : Fin m) (nd : Q.Nodup) : (level c w Q).Nodup :=
  List.filter_sublist.nodup nd

theorem unequal_nd (c : Row m) (w : Fin m) (nd : Q.Nodup) : (unequal c w Q).Nodup :=
  List.filter_sublist.nodup nd

theorem level_count (c : Row m) (w : Fin m) (Q : List (Fin m)) :
    (level c w Q).length + (unequal c w Q).length = Q.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm (fun a => decide (c a = c w)) Q).length_eq

theorem level_append (c : Row m) (w : Fin m) (O Y : List (Fin m)) :
    (level c w (O ++ Y)).length = (level c w O).length + (level c w Y).length := by
  simp [level]

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem level_bound (mn : Lowest c Y w) : (level c w (O ++ Y)).length ≤ k := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨_,_,_,unit⟩ := p.has_equal mn
  let V := level c w (O ++ Y)
  have nd := level_nd c w (List.nodup_append.mp p.nd).1
  have small : d + 1 < V.length := by
    have := p.short
    change k < V.length at large
    omega
  obtain ⟨a,av,b,bv,x,y,hx,hy,tr,ne⟩ := p.inside_edge nd
    (by rw [unit]; have := p.short; omega)
  have same (a) (ha : a ∈ V) : c a = c w := (mem_level.mp ha).2
  exact block_obstruction p.ok nd av bv tr.distinct
    (constant_stable nd same hx) (constant_stable nd same hy) ne tr.off
    (Nat.lt_trans (Nat.lt_succ_self _) small)
    (fun len => False.elim (Nat.not_lt_of_ge len small))

theorem dominance (mn : Lowest c Y w) : Dominant c Y (c w) := by
  refine ⟨mn.low,?_⟩
  intro a miss
  rcases p.members a with ao | ay | aj
  · have := p.restricted mn ao
    omega
  · exact False.elim (miss ay)
  rw [p.ones a aj]
  exact p.lim.pos w

end Support

end Transfers.Dimension
