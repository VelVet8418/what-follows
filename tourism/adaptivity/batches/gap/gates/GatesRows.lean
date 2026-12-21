import GatesCover

/-!
# Explicit passing inputs for the lower bounds
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {a b g k : Fin m}

structure Good (s : Board m) (x : Row m) : Prop where
  ok : s.OK x
  yes : s.Yes x

/-- Fill X to capacity, with d units removed at k. -/
def trim (s : Board m) (X : List (Fin m)) (k : Fin m) (d : Nat) : Row m :=
  fun i => if i ∈ X then s.c i - (if i = k then d else 0) else 0

theorem trim_good {d : Nat} (nx : X.Nodup) (lx : X.length = s.n + 1)
    (hk : k ∈ X) (le : d ≤ s.c k) (mass : (X.map s.c).sum = s.R + d)
    (ny : Y.Nodup) (ly : Y.length = s.n + 1) (apart : ∀ i ∈ Y, i ∉ X)
    (cap : s.S + 2 ≤ (Y.map s.c).sum) : s.Good (s.trim X k d) := by
  let z := s.trim X k d
  have small (i) : z i ≤ s.c i := by
    unfold z trim
    split
    · exact Nat.sub_le _ _
    exact Nat.zero_le _
  have same (i) (hi : i ∈ X.erase k) : z i = s.c i := by
    have ⟨ne,mem⟩ := nx.mem_erase_iff.mp hi
    simp [z,trim,ne,mem]
  have full : (X.map z).sum = s.R := by
    rw [Batch.list_mass _ hk] at mass
    have atK : z k = s.c k - d := by simp [z,trim,hk]
    rw [Batch.list_mass _ hk,atK,List.map_congr_left same]
    omega
  have off (i) (hi : i ∉ X) : z i = 0 := by simp [z,trim,hi]
  have ok : s.OK z := ⟨small,(Batch.total_supported nx off).trans full⟩
  exact ⟨ok,enough ok nx lx full ny ly apart cap⟩

def rowA (s : Board m) (a j : Fin m) := s.trim (j :: s.A) a (s.c j - 1)
def rowB (s : Board m) (g j : Fin m) := s.trim (j :: g :: s.B) g 0
def rowD (s : Board m) (g : Fin m) := s.trim s.side g 1
def rowV (s : Board m) (b a : Fin m) := s.trim (a :: s.side.erase b) a 0

theorem goodA (ha : a ∈ s.A) (hj : j ∈ s.tail) : s.Good (s.rowA a j) := by
  refine trim_good (List.nodup_cons.mpr ⟨s.ta hj,s.ndA⟩) (by simp [s.lenA])
    (List.mem_cons_of_mem _ ha) ?_ ?_ s.ndP s.lenP ?_ (Nat.le_of_eq s.massP.symm)
  · rw [s.ca _ ha]
    have := s.capT hj
    omega
  · rw [List.map_cons,List.sum_cons,s.massA,R]
    have := s.capT hj
    omega
  intro i hi mem
  rcases List.mem_cons.mp mem with rfl | k
  · exact s.tp hj hi
  exact s.ap k hi

theorem goodB (hg : g ∈ s.G) (hj : j ∈ s.O) : s.Good (s.rowB g j) := by
  obtain ⟨h,hh,ne⟩ := remaining hg s.ndG (Nat.le_of_eq s.lenG.symm)
  have ht := s.in_tail.mpr (.inl hj)
  have jg : j ≠ g := fun e => s.tg ht (e.symm ▸ hg)
  have nd : (j :: g :: s.B).Nodup := List.nodup_cons.mpr
    ⟨by simp [jg,s.tb ht],List.nodup_cons.mpr ⟨fun b => s.bg b hg,s.ndB⟩⟩
  refine trim_good nd (by simp [s.lenB]; have := s.large; omega)
    (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.zero_le _) ?_
    (List.nodup_cons.mpr ⟨fun a => s.ag a hh,s.ndA⟩) (by simp [s.lenA]) ?_ ?_
  · simp only [List.map_cons,List.sum_cons,s.co _ hj,s.cg _ hg,R]
    have := s.massB
    omega
  · intro i hi mem
    rcases List.mem_cons.mp hi with rfl | k
    · have ij : i ≠ j := fun e => s.tg ht (e ▸ hh)
      simp [ij,ne,show i ∉ s.B from fun b => s.bg b hh] at mem
    have ij : i ≠ j := fun e => s.ta ht (e ▸ k)
    have ig : i ≠ g := fun e => s.ag (e ▸ k) hg
    simp [ij,ig] at mem
    exact s.ab k mem
  · simp only [List.map_cons,List.sum_cons,s.massA,s.cg _ hh]
    omega

theorem goodD (hg : g ∈ s.G) : s.Good (s.rowD g) := by
  obtain ⟨j,hj⟩ := s.someO
  have ht := s.in_tail.mpr (.inl hj)
  refine trim_good s.ndP s.lenP (s.in_side.mpr (.inr hg))
    (by rw [s.cg _ hg]; decide) (by rw [s.massP,R])
    (List.nodup_cons.mpr ⟨s.ta ht,s.ndA⟩) (by simp [s.lenA]) ?_ ?_
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | k
    · exact s.tp ht
    exact s.ap k
  rw [List.map_cons,List.sum_cons,s.co _ hj,s.massA]; omega

theorem goodV (hb : b ∈ s.B) (ha : a ∈ s.A) : s.Good (s.rowV b a) := by
  obtain ⟨j,hj⟩ := s.someO
  have ht := s.in_tail.mpr (.inl hj)
  have bp := s.in_side.mpr (.inl hb)
  have ax : a ∉ s.side.erase b := fun h => s.ap ha (List.mem_of_mem_erase h)
  have bj : b ≠ j := fun e => s.tb ht (e ▸ hb)
  have by' : b ∉ s.A.erase a := fun h => s.ab (List.mem_of_mem_erase h) hb
  have jy : j ∉ s.A.erase a := fun h => s.ta ht (List.mem_of_mem_erase h)
  have nd : (b :: j :: s.A.erase a).Nodup := List.nodup_cons.mpr
    ⟨by simp [bj,by'],List.nodup_cons.mpr ⟨jy,s.ndA.erase _⟩⟩
  refine trim_good (List.nodup_cons.mpr ⟨ax,s.ndP.erase b⟩)
    (by rw [List.length_cons,List.length_erase_of_mem bp,s.lenP,Nat.add_sub_cancel])
    List.mem_cons_self (Nat.zero_le _) ?_ nd
    (by simp [List.length_erase_of_mem ha,s.lenA]; have := s.large; omega) ?_ ?_
  · have base := s.massP
    rw [Batch.list_mass _ bp,s.cb _ hb] at base
    rw [List.map_cons,List.sum_cons,s.ca _ ha,R]
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | k
    · have ia : i ≠ a := fun e => s.ab ha (e ▸ hb)
      simp [ia,s.ndP.not_mem_erase]
    rcases List.mem_cons.mp k with rfl | k
    · have ia : i ≠ a := fun e => s.ta ht (e.symm ▸ ha)
      have ip : i ∉ s.side.erase b := fun h => s.tp ht (List.mem_of_mem_erase h)
      simp [ia,ip]
    have ⟨ne,mem⟩ := s.ndA.mem_erase_iff.mp k
    have ip : i ∉ s.side.erase b := fun h => s.ap mem (List.mem_of_mem_erase h)
    simp [ne,ip]
  have base := s.massA
  rw [Batch.list_mass _ ha,s.ca _ ha] at base
  simp only [List.map_cons,List.sum_cons,s.cb _ hb,s.co _ hj]
  omega

#print axioms trim_good
#print axioms goodA
#print axioms goodB
#print axioms goodD
#print axioms goodV

end Transfers.Gates.Board
