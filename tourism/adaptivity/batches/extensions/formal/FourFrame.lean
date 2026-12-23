import RoundDelay
import RoundPeaks

/-!
# Coordinates for two top-three tests on four columns

On a fixed-total slice a successful triple omits a small coordinate.
The three coordinates left by any first query can be put in increasing
capacity order without changing the query model.
-/
namespace Transfers.Rounds.Four
variable {o d u v : Fin 4} {c x : Row 4} {R L K : Nat} {U V : Int}

structure Frame (o d u v : Fin 4) : Prop where
  perm : [o,d,u,v].Perm (List.finRange 4)

theorem Frame.first (f : Frame o d u v) : Frame o u d v :=
  ⟨(List.Perm.cons _ (List.Perm.swap _ _ _)).trans f.perm⟩

theorem Frame.last (f : Frame o d u v) : Frame o d v u :=
  ⟨(List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans f.perm⟩

theorem Frame.positions (f : Frame o d u v) (i : Fin 4) :
    i = o ∨ i = d ∨ i = u ∨ i = v := by
  simpa using f.perm.mem_iff.mpr (List.mem_finRange i)

theorem Frame.sum (f : Frame o d u v) (x : Row 4) :
    total x = x o + (x d + (x u + x v)) := by
  simpa [total] using (f.perm.map x).sum_nat.symm

theorem Frame.make (f : Frame o d u v) {z p i j : Nat}
    (fit : z ≤ c o ∧ p ≤ c d ∧ i ≤ c u ∧ j ≤ c v)
    (mass : z+p+i+j = R) :
    ∃ x, Feasible c R x ∧ x o = z ∧ x d = p ∧ x u = i ∧ x v = j := by
  have nd := f.perm.nodup_iff.mpr (List.nodup_finRange _)
  simp at nd
  let x : Row 4 := fun k => if k = o then z else if k = d then p else if k = u then i else j
  have h₀ : x o = z := by simp [x]
  have h₁ : x d = p := by simp [x,Ne.symm nd.1.1]
  have h₂ : x u = i := by simp [x,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1]
  have h₃ : x v = j := by simp [x,Ne.symm nd.1.2.2,Ne.symm nd.2.1.2,Ne.symm nd.2.2]
  refine ⟨x,⟨?_,?_⟩,h₀,h₁,h₂,h₃⟩
  · intro k
    rcases f.positions k with rfl|rfl|rfl|rfl <;> omega
  rw [f.sum x]
  omega

theorem ordered (o : Fin 4) (c : Row 4) :
    ∃ d u v, Frame o d u v ∧ c d ≤ c u ∧ c u ≤ c v := by
  have exists' : ∃ d u v, Frame o d u v := by
    have h := (List.perm_cons_erase (List.mem_finRange o)).symm
    have size := h.length_eq
    generalize (List.finRange 4).erase o = q at h size
    rw [List.length_cons,List.length_finRange] at size
    cases q with
    | nil => simp at size
    | cons d q =>
      cases q with
      | nil => simp at size
      | cons u q =>
        cases q with
        | nil => simp at size
        | cons v q =>
          have empty : q = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at size; omega)
          subst q
          exact ⟨d,u,v,⟨h⟩⟩
  obtain ⟨d,u,v,f⟩ := exists'
  by_cases a : c d ≤ c u
  · by_cases b : c u ≤ c v
    · exact ⟨_,_,_,f,a,b⟩
    by_cases e : c d ≤ c v
    · exact ⟨_,_,_,f.last,e,by omega⟩
    exact ⟨_,_,_,f.last.first,by omega,a⟩
  by_cases b : c d ≤ c v
  · exact ⟨_,_,_,f.first,by omega,b⟩
  by_cases e : c u ≤ c v
  · exact ⟨_,_,_,f.first.last,e,by omega⟩
  exact ⟨_,_,_,f.first.last.first,by omega,by omega⟩

def Small (x : Row 4) (L : Nat) := ∃ i, x i ≤ L

theorem small_iff (f : Frame o d u v) :
    Small x L ↔ x o ≤ L ∨ x d ≤ L ∨ x u ≤ L ∨ x v ≤ L := by
  constructor
  · rintro ⟨i,hi⟩
    rcases f.positions i with rfl|rfl|rfl|rfl <;> omega
  rintro (h|h|h|h) <;> exact ⟨_,h⟩

theorem omissions (mass : total x = R) (slack : (L : Int) = ↑R-U-1) :
    AboveN x 3 U ↔ Small x L := by
  constructor
  · rintro ⟨W,nd,len,large⟩
    let tail := (List.finRange 4).filter (fun k => !decide (k ∈ W))
    have sz : W.length + tail.length = 4 := by
      simpa [total,tail,List.map_const',List.sum_replicate_nat] using
        (total_eq_partial_add nd (fun _ => 1)).symm
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (show tail.length = 1 by omega)
    have sum : total x = (W.map x).sum + (tail.map x).sum := total_eq_partial_add nd x
    rw [hi,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sum
    exact ⟨i,by omega⟩
  rintro ⟨i,h⟩
  have mem := List.mem_finRange i
  have sum := ((List.perm_cons_erase mem).map x).sum_nat
  change total x = _ at sum
  rw [List.map_cons,List.sum_cons] at sum
  exact ⟨_,(List.nodup_finRange 4).erase i,by rw [List.length_erase_of_mem mem]; decide,by omega⟩

noncomputable def gate (c : Row 4) (L K : Nat) (x : Row 4) : Bool :=
  open Classical in decide (Small x L ∧ Small (other c x) K)

theorem gate_true : gate c L K x = true ↔ Small x L ∧ Small (other c x) K := by
  simp [gate]

theorem gate_flip (hx : Feasible c R x) : gate c K L (other c x) = gate c L K x := by
  rw [Bool.eq_iff_iff,gate_true,gate_true,other_other hx,and_comm]

theorem gate_eq (hx : Feasible c R x) (one : (L : Int) = ↑R-U-1)
    (two : (K : Int) = ↑(total c-R)-V-1) :
    voteN c 3 3 U V x = gate c L K x := by
  rw [Bool.eq_iff_iff,voteN_true,gate_true,PassN,omissions hx.2 one,omissions (other_feasible hx).2 two]

#print axioms ordered
#print axioms gate_eq
end Transfers.Rounds.Four
