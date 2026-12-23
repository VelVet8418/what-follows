import SevenStrong
import SevenMark

namespace Transfers.SevenTight
open SevenSmall SevenPattern ThirdPosition

variable {R A B C : Nat} {c : Row 7} {V : Int} {i j k l : Col}

theorem strong_row (nd : [i,j,k].Nodup)
    (a : 2 ≤ A ∧ A ≤ c i) (b : 2 ≤ B ∧ B ≤ c j) (d : 2 ≤ C ∧ C ≤ c k)
    (sum : A+B+C = R) (hi : i ∈ core) (hl : l ∈ core) (il : i ≠ l)
    (skip : k = l ∨ k ∉ core) (slack : V+B+c i+c l ≤ (mass c core : Int)) :
    Strong c R V i j k A B C := by
  let W := (core.erase i).erase l
  have nc : core.Nodup := by decide
  have mem := nc.mem_erase_iff.mpr (And.intro il.symm hl)
  have nw : W.Nodup := (nc.erase i).erase l
  have len : W.length = 3 := by
    unfold W
    rw [List.length_erase_of_mem mem,List.length_erase_of_mem hi]; rfl
  have wi : i ∉ W := fun h => nc.not_mem_erase (((nc.erase i).mem_erase_iff.mp h).2)
  have wk : k ∉ W := by
    rcases skip with rfl|skip
    · exact (nc.erase i).not_mem_erase
    exact fun h => skip (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have bound : V-1+↑B < (↑(W.map c).sum : Int) := by
    unfold mass at slack
    rw [Batch.list_mass c hi,Batch.list_mass c mem] at slack
    unfold W
    omega
  have distinct := nd
  simp at distinct
  obtain ⟨⟨ij,ik⟩,jk⟩ := distinct
  have perm : [i,k,j].Nodup := by simp [ij,ik,Ne.symm jk]
  obtain ⟨hx,yes⟩ := viable perm (by simp : j ∈ [j]) a.2 d.2 b.2
    (by omega : A+C+B=R) nw len wi wk bound
  let x := triple i k A C B j
  have xi : x i = A := by simp [x,triple]
  have xj : x j = B := by simp [x,triple,Ne.symm ij,jk]
  have xk : x k = C := by simp [x,triple,Ne.symm ik]
  have heavy (t) (ht : t ∈ [i,j,k]) : 2 ≤ x t := by
    simp at ht
    rcases ht with rfl|rfl|rfl <;> omega
  refine ⟨x,⟨hx,yes,nd,rfl,fun t ht => Nat.lt_of_lt_of_le (by decide : 0 < 2) (heavy t ht),?_⟩,
    heavy,xi,xj,xk⟩
  intro t ht
  simp at ht
  simp [x,triple,ht.1,ht.2.1,ht.2.2]

structure Window (c : Row 7) (R : Nat) (V : Int) : Prop extends Hard c R V 4 where
  low : V+2 ≤ (mass c top : Int)
  upper : (R : Int)+V ≤ (mass c four : Int)+c 5

def outer (c : Row 7) (R : Nat) (i : Col) := c i+c 4+c 5 < R
def close (c : Row 7) (R : Nat) (i j : Col) := R ≤ c i+c j+1

theorem Window.split (g : Window c R V) (hi : i ∈ core) (hj : j ∈ core) (ne : i ≠ j) :
    close c R i j ∨ c i+c j+c 5 < R := by
  have := g.cap
  have h := g.pair hi hj ne
  simp only [ite_eq_right (by decide : (4 : Nat) ≠ 3)] at h
  unfold close
  omega

theorem Window.reserve (g : Window c R V) (hi : i ∈ four) (hj : j ∈ four)
    (ne : i ≠ j) (big : outer c R i) (fit : close c R i j) (tail : k = 4 ∨ k = 5) :
    Strong c R V i j k (c i) (R-c i-c 5) (c 5) := by
  have ic := (by decide : four ⊆ core) hi
  have i4 : i ≠ 4 := (by decide : ∀ i : Col, i ∈ four → i ≠ 4) i hi
  have nd := (by decide : ∀ i j k : Col, i ∈ four → j ∈ four → i ≠ j →
    k = 4 ∨ k = 5 → [i,j,k].Nodup) i j k hi hj ne tail
  have room := g.room.2 rfl
  have ci := (core_leading g.toOrdered).hi i ic
  have s := g.desc 4 5 (by decide)
  have ck : c 5 ≤ c k := g.desc k 5 (by rcases tail with rfl|rfl <;> decide)
  have up := g.upper
  unfold outer at big
  unfold close at fit
  refine strong_row nd (by omega) (by omega) (by omega) (by omega) ic
    (l := 4) (by decide) i4 (by rcases tail with rfl|rfl <;> decide) ?_
  simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at up ⊢
  omega

theorem Window.full (g : Window c R V) (nd : [i,j,k].Nodup)
    (hi : i ∈ core) (hk : k ∈ core) (big : c i+c k+c 5 < R)
    (fits : R ≤ c i+c j+c k) :
    Strong c R V i j k (c i) (R-c i-c k) (c k) := by
  have ik : i ≠ k := by simp at nd; exact nd.1.2
  have ci := (core_leading g.toOrdered).hi i hi
  have ck := (core_leading g.toOrdered).hi k hk
  have room := g.room
  have := g.cap
  exact strong_row nd (by omega) (by omega) (by omega) (by omega) hi hk ik (.inl rfl) (by omega)

#print axioms Window.reserve
#print axioms Window.full
end Transfers.SevenTight
