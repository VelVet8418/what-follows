import GapInside

/-!
# The gate and the two possible supports

The gate g either joins n-1 members of B, or the inside support is A.
A single two-unit entry, wherever requested, must belong to O.
-/

namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {x : Row m} {U : List (Fin m)} {j : Fin m}

def FullExcept (s : Board m) (x : Row m) :=
  ∃ b ∈ s.B, ∀ i ∈ s.B, i ≠ b → x i = s.n + 4

def Two (s : Board m) (x : Row m) := ∃ i ∈ s.O, x i = 2

def Test (s : Board m) (x : Row m) :=
  if x s.g = 0 then
    ((s.A.map x).sum = s.S ∧ ∀ i ∈ s.B, x i = 0) ∨
    ((s.A.map x).sum + 1 = s.S ∧ s.Two x)
  else x s.g = 3 ∧ s.FullExcept x ∧ s.Two x

theorem Inside.tail_two (z : Inside s x U j) (hx : s.OK x) (eq : x j = 2) :
    s.Two x := by
  rcases s.in_tail.mp z.out with h | h
  · exact ⟨j,h,eq⟩
  have := s.cl _ h
  have := hx.1 j
  omega

theorem Inside.no_gate (z : Inside s x U j) (hx : s.OK x) (miss : s.g ∉ U) :
    s.Test x := by
  have floor (i) (hi : i ∈ U) : s.n + 3 ≤ s.c i := by
    rcases s.in_core.mp (z.sub hi) with h | h | h
    · rw [s.cb _ h]; omega
    · simp [s.ca _ h]
    · exact False.elim (miss (h ▸ hi))
  have sub : U ⊆ s.A := by
    intro i hi
    have eq := mass_tight (x := fun _ => s.n + 3) (y := s.c) floor (by
      rw [mass_const (a := s.n + 3) (fun _ _ => rfl), z.len]
      exact z.small) hi
    rcases s.in_core.mp (z.sub hi) with h | h | h
    · have := s.cb _ h; omega
    · exact h
    · exact False.elim (miss (h ▸ hi))
  have rev := reverse_sub z.nd sub (by simp [s.lenA,z.len])
  have a := mass_sub z.nd sub x
  have b := mass_sub s.ndA rev x
  have sum := z.mass
  have gate := z.off s.g (by simp [Ne.symm (s.tg z.out), miss])
  have pos := z.pos
  have le := Nat.le_trans (hx.1 j) (s.capT z.out).2
  simp only [Test,gate,↓reduceIte]
  by_cases one : x j = 1
  · left
    refine ⟨by omega, ?_⟩
    intro i hi
    apply z.off
    intro mem
    rcases List.mem_cons.mp mem with rfl | hu
    · exact s.tb z.out hi
    exact s.ab (sub hu) hi
  · exact .inr ⟨by omega,z.tail_two hx (by omega)⟩

theorem Inside.gate (z : Inside s x U j) (hx : s.OK x) (hg : s.g ∈ U) :
    s.Test x := by
  have gate : x s.g = 3 := by
    have := z.high _ hg
    have := hx.1 s.g
    have := s.cg
    omega
  let W := U.erase s.g
  have size : W.length = s.n - 1 := (List.length_erase_of_mem hg).trans (by rw [z.len])
  have nd : W.Nodup := z.nd.erase _
  have hi (i) (_ : i ∈ W) : x i ≤ s.n + 4 := Nat.le_trans (hx.1 i) (s.cap i).2
  have maxW := Batch.sum_le_const hi
  have sum : x j + (3 + (W.map x).sum) = s.S + 1 := by
    have := z.mass
    rw [Batch.list_mass x hg,gate] at this
    exact this
  have top := Nat.le_trans (hx.1 j) (s.capT z.out).2
  have shape : W.length * (s.n + 4) + 4 = s.S := by rw [size]; exact s.sizes.2
  have full (i) (h : i ∈ W) : x i = s.n + 4 := by
    exact mass_tight (y := fun _ => s.n + 4) hi (by
      rw [mass_const (a := s.n + 4) (fun _ _ => rfl)]
      omega) h
  have sub : W ⊆ s.B := by
    intro i h
    have eq := full i h
    have le := hx.1 i
    rcases s.in_core.mp (z.sub (List.mem_of_mem_erase h)) with b | a | g
    · exact b
    · have := s.ca _ a; omega
    · rw [g,s.cg] at le
      rw [g] at eq
      omega
  obtain ⟨b,hb,miss⟩ := untouched (Q := W) s.ndB (by
    rw [s.lenB,size]; have := s.large; omega)
  have subset : b :: W ⊆ s.B := by
    intro i h
    exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ hb) (fun m => sub m)
  have covered := reverse_sub (List.nodup_cons.mpr ⟨miss,nd⟩) subset
    (by rw [List.length_cons,size,s.lenB]; omega)
  unfold Test
  rw [ite_eq_right (show x s.g ≠ 0 by omega)]
  exact ⟨gate, ⟨b,hb,fun i h ne => full i ((List.mem_cons.mp (covered h)).resolve_left ne)⟩,
         z.tail_two hx (by omega)⟩

theorem necessary (hx : s.OK x) (yes : s.Yes x) : s.Test x := by
  obtain ⟨U,j,z⟩ := inside hx yes
  by_cases h : s.g ∈ U
  · exact z.gate hx h
  exact z.no_gate hx h

/-- The n entries of A and the outside entry exhaust the first row.
The untouched columns g and B certify the other row. -/
theorem passA (hx : s.OK x) (hj : j ∈ s.tail)
    (sum : x j + (s.A.map x).sum = s.R) : s.Yes x := by
  have nd := List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩
  have eq : ((j :: s.A).map x).sum = s.R := sum
  have off (i) (miss : i ∉ j :: s.A) : x i = 0 := outside_zero nd (Nat.le_of_eq (hx.2.trans eq.symm)) miss
  have dropB (i) (hi : i ∈ s.B) : other s.c x i = s.c i := by
    have ij : i ≠ j := fun e => s.tb hj (e ▸ hi)
    have ia : i ∉ s.A := fun h => s.ab h hi
    simp [other,off i (by simp [ij,ia])]
  have gb : s.g ∉ s.B := fun h => s.bg h rfl
  have ga : s.g ∉ s.A := fun h => s.ag h rfl
  have zero := off s.g (by simp [Ne.symm (s.tg hj),ga])
  apply s.yes_iff.mpr
  refine ⟨⟨j :: s.A, nd, by simp [s.lenA], ?_⟩,
    ⟨s.g :: s.B, List.nodup_cons.mpr ⟨gb,s.ndB⟩, by simp [s.lenB], ?_⟩⟩
  · rw [eq,R]; omega
  · rw [List.map_cons,List.sum_cons,List.map_congr_left dropB,s.massB,other,zero,s.cg]
    omega

/-- The other support omits b from B. Column b and A certify the second row. -/
theorem passB (hx : s.OK x) (g : x s.g = 3) (b : s.FullExcept x)
    (two : s.Two x) : s.Yes x := by
  obtain ⟨i,hi,full⟩ := b
  obtain ⟨k,hk,eq⟩ := two
  have kt := s.in_tail.mpr (.inl hk)
  let W := s.B.erase i
  have len : W.length = s.n - 1 := (List.length_erase_of_mem hi).trans (by rw [s.lenB])
  have flat (t) (ht : t ∈ W) : x t = s.n + 4 :=
    full t (List.mem_of_mem_erase ht) (s.ndB.mem_erase_iff.mp ht).1
  have kg := s.tg kt
  have kw : k ∉ W := fun h => s.tb kt (List.mem_of_mem_erase h)
  have gw : s.g ∉ W := fun h => s.bg (List.mem_of_mem_erase h) rfl
  have nd : (k :: s.g :: W).Nodup :=
    List.nodup_cons.mpr ⟨by simp [kg,kw],List.nodup_cons.mpr ⟨gw,s.ndB.erase i⟩⟩
  have sum : ((k :: s.g :: W).map x).sum = s.R := by
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,eq,g,mass_const flat,len,R]
    have := s.sizes.2
    omega
  have keep (a) (ha : a ∈ i :: s.A) : other s.c x a = s.c a := by
    have miss : a ∉ k :: s.g :: W := by
      rcases List.mem_cons.mp ha with rfl | ha
      · have mw : a ∉ W := s.ndB.not_mem_erase
        have ak : a ≠ k := fun e => s.tb kt (e ▸ hi)
        simp [mw,s.bg hi,ak]
      have ak : a ≠ k := fun e => s.ta kt (e ▸ ha)
      have aw : a ∉ W := fun h => s.ab ha (List.mem_of_mem_erase h)
      simp [ak,s.ag ha,aw]
    have zero := outside_zero nd (x := x) (Nat.le_of_eq (hx.2.trans sum.symm)) miss
    simp [other,zero]
  apply s.yes_iff.mpr
  refine ⟨⟨k :: s.g :: W,nd,by simp [len]; have := s.large; omega,?_⟩,
    ⟨i :: s.A,List.nodup_cons.mpr ⟨fun h => s.ab h hi,s.ndA⟩,by simp [s.lenA],?_⟩⟩
  · rw [sum,R]; omega
  · rw [List.map_congr_left keep,List.map_cons,List.sum_cons,s.cb _ hi,s.massA]
    have := s.sizes.1
    omega

theorem classifies (hx : s.OK x) : s.Yes x ↔ s.Test x := by
  refine ⟨necessary hx, ?_⟩
  unfold Test
  split
  · rename_i gate
    rintro (⟨all,empty⟩ | ⟨short,j,hj,two⟩)
    · have sum : (s.core.map x).sum = s.S := by
        simp [core,List.map_congr_left empty,all,gate,List.map_const',List.sum_replicate_nat]
      have tail : ∃ j ∈ s.tail, 0 < x j := by
        apply Classical.byContradiction
        intro none
        have flat (j) (miss : j ∉ s.core) : x j = 0 := Nat.eq_zero_of_not_pos
          (fun h => none ⟨j,(s.cover j).resolve_left miss,h⟩)
        have := Batch.total_supported s.ndC flat
        rw [hx.2,R,sum] at this
        omega
      obtain ⟨j,hj,pos⟩ := tail
      have le := Batch.subtotal_le (List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩) x
      rw [List.map_cons,List.sum_cons,hx.2,R] at le
      exact passA hx hj (by unfold R; omega)
    · exact passA hx (s.in_tail.mpr (.inl hj)) (by unfold R; omega)
  · rintro ⟨g,b,o⟩
    exact passB hx g b o

#print axioms necessary
#print axioms passA
#print axioms passB
#print axioms classifies

end Transfers.Gap.Board
