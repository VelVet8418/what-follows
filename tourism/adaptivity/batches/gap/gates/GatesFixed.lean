import GatesForce
import GatesCells

/-!
# A fixed list must leave either only units or at most one position hidden
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}

/-- Any two distinct positions in the side block can be separated.
For a gate, use the other gate. Within B vary the omitted position. -/
theorem side_pair (hi : i ∈ s.side) (hj : j ∈ s.side) (ne : i ≠ j) :
    ∃ x, s.Good x ∧ ((2 ≤ x i ∧ x j = 0) ∨ (2 ≤ x j ∧ x i = 0)) := by
  obtain ⟨k,hk⟩ := s.someO
  rcases s.in_side.mp hi with ib | ig
  · rcases s.in_side.mp hj with jb | jg
    · obtain ⟨a,ha⟩ := s.someA
      exact ⟨_,goodV jb ha,.inl ⟨by rw [atVB ib ne]; omega,zeroVB jb ha⟩⟩
    obtain ⟨g,hg,diff⟩ := remaining jg s.ndG (Nat.le_of_eq s.lenG.symm)
    exact ⟨_,goodB hg hk,.inl ⟨by rw [atB ib]; omega,zeroG jg hk diff.symm⟩⟩
  rcases s.in_side.mp hj with jb | jg
  · obtain ⟨g,hg,diff⟩ := remaining ig s.ndG (Nat.le_of_eq s.lenG.symm)
    exact ⟨_,goodB hg hk,.inr ⟨by rw [atB jb]; omega,zeroG ig hk diff.symm⟩⟩
  exact ⟨_,goodB ig hk,.inl ⟨by rw [atG ig]; decide,zeroG jg hk ne.symm⟩⟩

theorem fixed_lower (works : Sufficient s.c s.R s.answer Q) : s.cost ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i,hi,mi⟩ := untouched (Q := Q) s.ndActive (by rw [s.lenActive]; exact short)
  obtain ⟨j,_,hole⟩ := untouched (Q := i :: Q) (List.nodup_finRange m) (by
    rw [List.length_finRange,List.length_cons]
    have := s.lenL
    have := s.size
    omega)
  rw [List.mem_cons,not_or] at hole
  have ne : j ≠ i := hole.1
  have mj := hole.2
  have cert (x) (good : s.Good x) : s.Forces x Q := fun y hy same =>
    (works _ _ good.ok hy same).symm.trans good.yes
  obtain ⟨g,hg⟩ := s.someG
  have d := goodD hg
  by_cases ip : i ∈ s.side
  · by_cases jp : j ∈ s.side
    · obtain ⟨x,pass,which⟩ := side_pair ip jp ne.symm
      rcases which with ⟨big,zero⟩ | ⟨big,zero⟩
      · exact pass.clash (cert x pass) big zero mi mj
      exact pass.clash (cert x pass) big zero mj mi
    exact d.clash (cert _ d) (bigD ip) (zeroD jp) mi mj
  have jp : j ∉ s.side := fun h => d.clash (cert _ d) (bigD h) (zeroD ip) mj mi
  rcases List.mem_append.mp hi with h | h
  · have ia := (s.split.mp h).resolve_left ip
    obtain ⟨b,hb⟩ := s.someB
    have pass := goodV hb ia
    have empty : s.rowV b i j = 0 := by
      have miss : j ∉ s.side.erase b := fun mem => jp (List.mem_of_mem_erase mem)
      simp [rowV,trim,ne,miss]
    exact pass.clash (cert _ pass) (i := i) (by rw [atV ia]; omega) empty mi mj
  have pass := goodB hg h
  have empty : s.rowB g i j = 0 := by
    have jg : j ≠ g := fun e => jp (s.in_side.mpr (.inr (e.symm ▸ hg)))
    have jb : j ∉ s.B := fun mem => jp (s.in_side.mpr (.inl mem))
    simp [rowB,trim,ne,jg,jb]
  exact pass.clash (cert _ pass) (i := i) (by rw [atO h]; decide) empty mi mj

#print axioms side_pair
#print axioms fixed_lower

end Transfers.Gates.Board
