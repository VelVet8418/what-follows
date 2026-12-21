import GatesInner

/-!
# Two kinds of passing row that extend outside the core
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {U : List (Fin m)} {g : Fin m}

def OuterA (s : Board m) (x : Row m) :=
  (s.side.map x).sum = 0 ∧
  ∃ j ∈ s.tail, 0 < x j ∧ x j + (s.A.map x).sum = s.R

def OuterB (s : Board m) (x : Row m) :=
  (∀ i ∈ s.B, 0 < x i) ∧ (s.G.map x).sum = 3 ∧
  (s.side.map x).sum + 2 = s.R ∧ ∃ j ∈ s.O, x j = 2

structure Outside (s : Board m) (x : Row m) (U : List (Fin m)) (j : Fin m) : Prop where
  nd : U.Nodup
  len : U.length = s.n
  sub : U ⊆ s.core
  tip : j ∈ s.tail
  pos : 0 < x j
  off : ∀ i, i ∉ j :: U → x i = 0
  mass : x j + (U.map x).sum = s.R
  bound : (U.map s.c).sum ≤ s.S

theorem Witness.outside (w : s.Witness x X) (hx : s.OK x) (hj : j ∈ X)
    (tail : j ∈ s.tail) : s.Outside x (X.erase j) j := by
  have len : (X.erase j).length = s.n := by
    rw [List.length_erase_of_mem hj,w.len,Nat.add_sub_cancel]
  have mass := w.mass
  rw [Batch.list_mass _ hj] at mass
  refine ⟨w.nd.erase _,len,?_,tail,(w.mem _).mp hj,
    fun i hi => w.off (fun h => hi ((List.perm_cons_erase hj).mem_iff.mp h)),mass,w.drop _ hj⟩
  intro i hi
  rcases s.cover i with h | h
  · exact h
  have le := Batch.sum_le_const (L := (X.erase j).erase i) (x := x) (t := s.n + 4)
    (fun k _ => Nat.le_trans (hx.1 k) (s.cap k).2)
  rw [List.length_erase_of_mem hi,len] at le
  rw [Batch.list_mass _ hi,R] at mass
  have := s.sizes
  have := Nat.le_trans (hx.1 i) (s.capT h).2
  have := Nat.le_trans (hx.1 j) (s.capT tail).2
  omega

theorem Outside.no_gate (z : s.Outside x U j) (miss : ∀ i ∈ U, i ∉ s.G) :
    s.OuterA x := by
  have floor (i) (hi : i ∈ U) : s.n + 3 ≤ s.c i := by
    rcases s.in_core.mp (z.sub hi) with b | a | g
    · rw [s.cb _ b]; omega
    · rw [s.ca _ a]; omega
    exact False.elim (miss i hi g)
  have sub : U ⊆ s.A := by
    intro i hi
    have eq := mass_tight (x := fun _ => s.n + 3) (y := s.c) floor (by
      rw [mass_const (a := s.n + 3) (fun _ _ => rfl), z.len]
      exact z.bound) hi
    rcases s.in_core.mp (z.sub hi) with b | a | g
    · have := s.cb _ b; omega
    · exact a
    exact False.elim (miss i hi g)
  have flat (i) (hi : i ∈ s.side) : x i = 0 := by
    apply z.off
    intro h
    rcases List.mem_cons.mp h with rfl | k
    · exact s.tp z.tip hi
    exact s.ap (sub k) hi
  refine ⟨by rw [mass_const flat,Nat.mul_zero],j,z.tip,z.pos,?_⟩
  rw [← mass_eq z.nd s.ndA sub (by simp [s.lenA,z.len]) x]
  exact z.mass

theorem Outside.gate (z : s.Outside x U j) (hx : s.OK x) (hg : g ∈ U)
    (gate : g ∈ s.G) : s.OuterB x := by
  let W := U.erase g
  have len : W.length = s.n - 1 := (List.length_erase_of_mem hg).trans (by rw [z.len])
  have bound (i) (_ : i ∈ W) : x i ≤ s.n + 4 := Nat.le_trans (hx.1 i) (s.cap i).2
  have top := Batch.sum_le_const bound
  have sum : x j + (x g + (W.map x).sum) = s.S + 1 := by
    rw [← Batch.list_mass _ hg]
    exact z.mass
  have lo := Nat.le_trans (hx.1 j) (s.capT z.tip).2
  have gg := hx.1 g
  rw [s.cg _ gate] at gg
  have cap : W.length * (s.n + 4) + 4 = s.S := by rw [len]; exact s.sizes
  have j2 : x j = 2 := by omega
  have g3 : x g = 3 := by omega
  have jo : j ∈ s.O := by
    rcases s.in_tail.mp z.tip with k | k
    · exact k
    have := s.cl _ k
    have := hx.1 j
    omega
  have full (i) (h : i ∈ W) : x i = s.n + 4 := by
    exact mass_tight (y := fun _ => s.n + 4) bound (by
      rw [mass_const (a := s.n + 4) (fun _ _ => rfl)]
      omega) h
  have sub : W ⊆ s.B := by
    intro i h
    have eq := full i h
    have le := hx.1 i
    rcases s.in_core.mp (z.sub (List.mem_of_mem_erase h)) with b | a | k
    · exact b
    · have := s.ca _ a; omega
    · have := s.cg _ k; omega
  have rev := reverse_sub (z.nd.erase _) sub (Nat.le_of_eq (s.lenB.trans len.symm))
  have bsum := mass_eq (z.nd.erase _) s.ndB sub (Nat.le_of_eq (s.lenB.trans len.symm)) x
  change (W.map x).sum = (s.B.map x).sum at bsum
  have gsum := Batch.cell_le_mass x gate
  have eq := s.side_sum x
  have all := Batch.subtotal_le (List.nodup_cons.mpr ⟨s.tp z.tip,s.ndP⟩) x
  rw [List.map_cons,List.sum_cons,hx.2,R] at all
  refine ⟨fun i h => by rw [full i (rev h)]; omega,by omega,?_,j,jo,j2⟩
  unfold R
  omega

theorem shape (hx : s.OK x) (yes : s.Yes x) :
    s.OuterA x ∨ s.OuterB x ∨ s.Inner x := by
  obtain ⟨W,w⟩ := witness hx yes
  by_cases out : ∃ j ∈ W, j ∈ s.tail
  · obtain ⟨j,hj,tail⟩ := out
    have z := w.outside hx hj tail
    by_cases gate : ∃ g ∈ W.erase j, g ∈ s.G
    · obtain ⟨g,hg,k⟩ := gate
      exact .inr (.inl (z.gate hx hg k))
    exact .inl (z.no_gate (fun i hi gi => gate ⟨i,hi,gi⟩))
  exact .inr (.inr (w.inner hx (fun {i} hi =>
    (s.cover i).resolve_right (fun h => out ⟨i,hi,h⟩))))

#print axioms Witness.outside
#print axioms Outside.no_gate
#print axioms Outside.gate
#print axioms shape

end Transfers.Gates.Board
