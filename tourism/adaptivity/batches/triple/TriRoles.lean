import TriBuild

/-!
# Large and movable companions

If some companion exceeds t+1, redistribute their sum so that both reach
t+1. Every position still above t+1 was already above it before the change.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

variable {B C : List (Fin m)} {β : Row m}

structure Roles (A : List (Fin m)) (α : Row m) (t : Nat) (B C : List (Fin m)) :
    Prop where
  perm : (B ++ C).Perm A
  movable : ∀ i ∈ B, α i ≤ t + 1
  large : ∀ i ∈ C, t + 1 < α i
  balanced : C ≠ [] → ∀ i ∈ A, t + 1 ≤ α i

namespace Roles
variable (r : Roles A α t B C)
include r

theorem ba (hi : i ∈ B) : i ∈ A := r.perm.subset (List.mem_append_left _ hi)
theorem ca (hi : i ∈ C) : i ∈ A := r.perm.subset (List.mem_append_right _ hi)
theorem bc (hi : i ∈ B) : i ∉ C := by
  intro hc
  have := r.large i hc
  have := r.movable i hi
  omega

theorem split (hi : i ∈ A) : i ∈ B ∨ i ∈ C := List.mem_append.mp (r.perm.mem_iff.mpr hi)

theorem lengths (la : A.length = 2) : B.length + C.length = 2 := by
  simpa only [List.length_append] using r.perm.length_eq.trans la

theorem bn (nd : A.Nodup) : B.Nodup := (List.nodup_append.mp (r.perm.symm.nodup nd)).1
theorem cn (nd : A.Nodup) : C.Nodup := (List.nodup_append.mp (r.perm.symm.nodup nd)).2.1

end Roles

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

theorem redistribute (eq : (A.map β).sum = (A.map α).sum)
    (bounds : ∀ i ∈ A, t ≤ β i ∧ β i ≤ c i) :
    Normal c R u v E p L A W β t := by
  have shape : Shape c u E p A W β t :=
    ⟨n.ad, n.wd, n.la, n.lw, n.ae, n.we, n.aw, n.pos, fun i hi => (bounds i hi).1,
      by rw [eq]; exact n.cap, fun i hi => (bounds i hi).2, n.room⟩
  exact shape.normal s (by rw [eq]; exact n.j_eq s) n.v_lt (n.bound s)

theorem balance :
    ∃ β B C, Normal c R u v E p L A W β t ∧ Roles A β t B C ∧
      ∀ i ∈ C, t + 1 < α i := by
  by_cases small : ∀ i ∈ A, α i ≤ t + 1
  · exact ⟨α,A,[],n,⟨by simp,small,by simp,by simp⟩,by simp⟩
  obtain ⟨a,ha,big⟩ : ∃ a ∈ A, t + 1 < α a := by
    apply Classical.byContradiction
    intro no
    exact small fun a ha => Nat.le_of_not_gt fun e => no ⟨a,ha,e⟩
  have lower : (A.map (fun _ => t + 1)).sum ≤ (A.map α).sum := by
    have bound := mass_sum_le (U := A.erase a) (x := fun _ => t)
      (y := α) (fun k hk => n.order k (List.mem_of_mem_erase hk))
    simp only [List.map_const', List.sum_replicate_nat, List.length_erase_of_mem ha, n.la]
      at bound
    rw [Batch.list_mass α ha, List.map_const', List.sum_replicate_nat, n.la]
    omega
  let up (i) := max (t + 1) (α i)
  obtain ⟨β, eq, bounds, _⟩ := allocate_bounded n.ad α (fun _ => t + 1) up _
    (fun _ _ => Nat.le_max_left ..) lower
    (mass_sum_le (fun _ _ => Nat.le_max_right ..))
  have room (i) (hi : i ∈ A) : up i ≤ c i :=
    Nat.max_le.mpr ⟨Nat.le_trans n.room (s.high i (n.ae hi)), n.fit i hi⟩
  have ok := n.redistribute s eq (fun i hi =>
    ⟨Nat.le_trans (Nat.le_succ _) (bounds i hi).1,
      Nat.le_trans (bounds i hi).2 (room i hi)⟩)
  let test (i) := decide (β i ≤ t + 1)
  let B := A.filter test
  let C := A.filter (fun i => !test i)
  have large (i) (hi : i ∈ C) : t + 1 < β i :=
    Nat.lt_of_not_ge (by simpa [C, test] using (List.mem_filter.mp hi).2)
  refine ⟨β,B,C,ok,⟨List.filter_append_perm _ _, ?_, large, fun _ i hi => (bounds i hi).1⟩, ?_⟩
  · exact fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  · intro i hi
    have := large i hi
    have := (bounds i (List.mem_filter.mp hi).1).2
    unfold up at this
    omega

end Normal

#print axioms Normal.balance

end Transfers.Triple
