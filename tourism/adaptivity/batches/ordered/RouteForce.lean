import RouteRows

/-!
# Two compulsory observations

The support argument follows GapForce. The core argument here also
excludes moving the last unit onto a column of capacity three, since
the high route remains regular.
-/
namespace Transfers.OrderedGap.Board
open Gap
variable {m : Nat} {d : Board m} {x : Row m} {P Q : List (Fin m)} {i j a : Fin m}

def Forces (d : Board m) (x : Row m) (Q : List (Fin m)) :=
  ∀ y, d.OK y → Agree Q x y → d.Yes y

private theorem support (hx : d.OK x) (yes : d.Yes x) :
    ∃ W : List (Fin m), W.Nodup ∧ W.length = d.s + 1 ∧
      ∀ k, k ∈ W ↔ 0 < x k := by
  obtain ⟨U,j,z⟩ := shape hx yes
  have miss : j ∉ U := fun h => z.out (z.route.sub h)
  refine ⟨j :: U,List.nodup_cons.mpr ⟨miss,z.route.nd⟩,by simp [z.route.len],?_⟩
  intro k
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | hk
    · exact z.pos
    · have := z.high k hk; omega
  · intro pos
    exact Decidable.byContradiction fun h => (Nat.ne_of_gt pos) (z.off _ h)

theorem required (hx : d.OK x) (yes : d.Yes x) (short : Q.length < d.cost)
    (cert : d.Forces x Q) (big : 2 ≤ x i) : i ∈ Q := by
  apply Decidable.byContradiction
  intro hi
  obtain ⟨W,nd,len,mem⟩ := support hx yes
  obtain ⟨j,_,hole⟩ := untouched (Q := W ++ Q) (List.nodup_finRange m) (by
    rw [List.length_append,len,List.length_finRange]
    have := d.room
    omega)
  rw [List.mem_append,not_or] at hole
  have empty := Nat.eq_zero_of_not_pos fun h => hole.1 ((mem j).mpr h)
  have ij : i ≠ j := by intro eq; rw [eq] at big; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ij (by omega) (by
    rw [empty]; exact d.pos j)
  have good := cert y hy (Batch.transfer_agree tr hi hole.2)
  obtain ⟨V,_,lenV,insideV⟩ := support hy good
  have sub : j :: W ⊆ V := by
    intro k hk
    apply (insideV k).mpr
    rcases List.mem_cons.mp hk with rfl | h
    · rw [tr.gain]; omega
    by_cases ki : k = i
    · rw [ki]; have := tr.loss; omega
    have kj : k ≠ j := fun e => hole.1 (e ▸ h)
    rw [← tr.off k ki kj]
    exact (mem k).mp h
  have := (List.nodup_cons.mpr ⟨hole.1,nd⟩).length_le_of_subset sub
  rw [List.length_cons,len,lenV] at this
  omega

/-- A hidden unit forces observation of all unused core positions. -/
theorem require_core (r : d.Route P) (reg : d.Regular P) (ha : a ∈ P) (hj : j ∈ d.L)
    (hidden : j ∉ Q) (cert : d.Forces (d.altRow P a j) Q)
    (hi : i ∈ d.core) (out : i ∉ P) : i ∈ Q := by
  apply Decidable.byContradiction
  intro mi
  have ht : j ∈ d.outside := List.mem_append.mpr (.inr hj)
  have ji : j ≠ i := fun e => d.tc ht (e.symm ▸ hi)
  have xi : d.altRow P a j i = 0 := by simp [altRow,Ne.symm ji,out]
  obtain ⟨hx,_,big,xj⟩ := alt_pattern r reg ha ht
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ji (by rw [xj]; exact d.pos j)
    (by rw [xi]; exact d.pos i)
  have good := cert y hy (Batch.transfer_agree tr hidden mi)
  obtain ⟨B,k,u⟩ := shape hy good
  have sub : P ⊆ B := by
    intro b hb
    have bj : b ≠ j := fun e => d.notH ht (r.sub (e ▸ hb))
    have bi : b ≠ i := fun e => out (e ▸ hb)
    apply (u.support _ (r.sub hb)).mpr
    rw [← tr.off _ bj bi]
    have := big b hb
    omega
  have rev := reverse_sub r.nd sub (by simp [r.len,u.route.len])
  have ik : i = k := by
    apply Decidable.byContradiction
    intro ne
    have ib : i ∉ B := fun h => out (rev h)
    have zero := u.off i (by simp [ne,ib])
    have := tr.gain
    omega
  have primary := u.restrict ((List.mem_append.mp (show k ∈ d.core by rw [← ik]; exact hi)).resolve_left u.out)
  have := mass_sub r.nd sub d.c
  unfold Primary at primary
  unfold Regular at reg
  omega

#print axioms required
#print axioms require_core

end Transfers.OrderedGap.Board
