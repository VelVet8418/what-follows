import GatesBoard

/-!
# Why the two witness lists cannot overlap
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}

/-- Only the core has capacity in excess of two. -/
def extra (s : Board m) : Row m := fun i => s.c i - 2

theorem extra_total (s : Board m) :
    total s.extra + s.core.length * 2 = (s.core.map s.c).sum := by
  have off (a) (h : a ∉ s.core) : s.extra a = 0 :=
    Nat.sub_eq_zero_of_le (s.capT ((s.cover a).resolve_left h)).2
  rw [Batch.total_supported s.ndC off]
  have lo (a) (h : a ∈ s.core) : 2 ≤ s.c a := by have := s.capC h; omega
  have z := mass_other_sum (U := s.core) (c := s.c) (x := fun _ => 2) lo
  rw [mass_const (a := 2) (fun _ _ => rfl)] at z
  rw [Nat.add_comm]
  exact z

theorem cap_bound (s : Board m) (nx : X.Nodup) :
    (X.map s.c).sum + s.core.length * 2 ≤ (s.core.map s.c).sum + X.length * 2 := by
  have le : (X.map s.c).sum ≤ (X.map s.extra).sum + X.length * 2 := by
    clear nx
    induction X with
    | nil => simp
    | cons a X ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have : s.c a ≤ s.extra a + 2 := by unfold extra; omega
      omega
  have := Batch.subtotal_le nx s.extra
  have := s.extra_total
  omega

theorem upper (s : Board m) (nx : X.Nodup) (len : X.length ≤ 2 * s.n + 1) :
    (X.map s.c).sum ≤ s.S + s.S + 2 := by
  have := s.cap_bound nx
  rw [s.lenC,s.massC] at this
  omega

/-- Any list carrying all first-row mass needs a full r places, and
the second witness has to avoid every one of them. -/
theorem separate (hx : s.OK x) (nx : X.Nodup) (lx : X.length ≤ s.n + 1)
    (full : (X.map x).sum = s.R) (ny : Y.Nodup) (ly : Y.length = s.n + 1)
    (big : s.S + 2 ≤ (Y.map (other s.c x)).sum) :
    X.length = s.n + 1 ∧ ∀ i ∈ X, i ∉ Y := by
  let Z := Y.filter (fun a => decide (a ∉ X))
  have inZ (a) : a ∈ Z ↔ a ∈ Y ∧ a ∉ X := by simp [Z]
  have nz : Z.Nodup := ny.filter _
  have nd := paired nx nz (fun a ha h => ((inZ a).mp h).2 ha)
  have xsub : X ⊆ X ++ Z := fun _ h => List.mem_append.mpr (.inl h)
  have ysub : Y ⊆ X ++ Z := by
    intro a ha
    by_cases e : a ∈ X
    · exact List.mem_append.mpr (.inl e)
    exact List.mem_append.mpr (.inr ((inZ _).mpr ⟨ha,e⟩))
  have a := mass_sub nx xsub x
  have b := mass_sub ny ysub (other s.c x)
  have z := mass_other_sum (U := X ++ Z) (c := s.c) (x := x) (fun i _ => hx.1 i)
  have large : 2 * s.n + 1 < (X ++ Z).length := by
    apply Nat.lt_of_not_ge
    intro h
    have := s.upper nd h
    unfold R at full
    omega
  rw [List.length_append] at large
  have sub : Z ⊆ Y := fun {i} h => ((inZ i).mp h).1
  have := nz.length_le_of_subset sub
  refine ⟨by omega,?_⟩
  intro i hi hy
  exact ((inZ i).mp (reverse_sub nz sub (by omega) hy)).2 hi

structure Witness (s : Board m) (x : Row m) (X : List (Fin m)) : Prop where
  nd : X.Nodup
  len : X.length = s.n + 1
  mass : (X.map x).sum = s.R
  mem : ∀ i, i ∈ X ↔ 0 < x i
  cap : (X.map s.c).sum ≤ s.S + 2
  drop : ∀ i ∈ X, ((X.erase i).map s.c).sum ≤ s.S

theorem witness (hx : s.OK x) (yes : s.Yes x) : ∃ X, s.Witness x X := by
  obtain ⟨⟨U,nu,lu,first⟩,V,nv,lv,second⟩ := s.yes_iff.mp yes
  have big : s.S + 2 ≤ (V.map (other s.c x)).sum := by omega
  have full : (U.map x).sum = s.R := by
    have h := Batch.subtotal_le nu x
    rw [hx.2,R] at h
    unfold R
    omega
  have apart := (separate hx nu (Nat.le_of_eq lu) full nv lv big).2
  have nd := paired nu nv apart
  have bound := s.cap_bound nd
  rw [List.map_append,List.sum_append,List.length_append,lu,lv,s.lenC,s.massC] at bound
  have limit := mass_sum_le (U := V) (x := other s.c x) (y := s.c)
    (fun i _ => Nat.sub_le _ _)
  refine ⟨U,nu,lu,full,?_,by omega,?_⟩
  · intro i
    constructor
    · intro hi
      apply Nat.pos_of_ne_zero
      intro e
      rw [Batch.list_mass x hi,e,Nat.zero_add] at full
      have le := List.length_erase_of_mem hi
      have := (separate hx (nu.erase i) (by omega) full nv lv big).1
      omega
    · intro pos
      apply Decidable.byContradiction
      exact fun h => (Nat.ne_of_gt pos) (outside_zero nu (Nat.le_of_eq (hx.2.trans full.symm)) h)
  · intro i hi
    have nd' := paired (nu.erase i) nv (fun a h => apart _ (List.mem_of_mem_erase h))
    have h := s.upper nd' (by rw [List.length_append,List.length_erase_of_mem hi,lu,lv]; omega)
    rw [List.map_append,List.sum_append] at h
    omega

#print axioms cap_bound
#print axioms separate
#print axioms witness

end Transfers.Gates.Board
