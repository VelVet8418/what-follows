import SevenHeavy
import ThirdBound
import SixTight

/-!
# Uniform restrictions on a seven-column loss of two questions

Indices are zero-based. Thresholds in this namespace are inclusive.
The last candidate is index d+1 at depth d in {3,4}.
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R d B : Nat} {c : Row 7} {V : Int} {i j : Fin 7}

def core : List (Fin 7) := [0,1,2,3,4]
def four : List (Fin 7) := [0,1,2,3]
def top : List (Fin 7) := [0,1,2]

def mass (c : Row 7) (Q : List (Fin 7)) := (Q.map c).sum

structure Ordered (c : Row 7) : Prop where
  pos : ∀ i, 0 < c i
  desc : ∀ i j, i ≤ j → c j ≤ c i

structure Hard (c : Row 7) (R : Nat) (V : Int) (d : Nat) : Prop extends Ordered c where
  high : 6 ≤ R
  cap : (R : Int) + V ≤ mass c core
  tree : AdaptiveAtMost c R (label c R V) d
  loss : ¬ TwoBatchAtMost c R (label c R V) (d+1)

theorem Hard.depth (g : Hard c R V d) : d = 3 ∨ d = 4 := by
  by_cases low : d ≤ 2
  · exact False.elim (g.loss ((depth_two g.tree low).mono (by omega)))
  by_cases high : 5 ≤ d
  · exact False.elim (g.loss (ExactTotal.ask_all_but_one (by decide) (by omega)))
  omega

theorem Hard.room (g : Hard c R V d) :
    2 ≤ c 4 ∧ (d = 4 → 2 ≤ c 5) := by
  have depth := g.depth
  constructor
  · apply Nat.le_of_not_gt
    intro small
    have ok : Sufficient c R (label c R V) four := by
      apply DisjointSupport.hide_units
      intro i hi
      have ge : (4 : Fin 7) ≤ i := (by decide : ∀ i : Fin 7, i ∉ four → 4 ≤ i) i hi
      have := g.desc 4 i ge
      have := g.pos i
      omega
    exact g.loss ((two_batch_of_sufficient ok).mono (by change 4 ≤ d+1; omega))
  intro eq
  apply Nat.le_of_not_gt
  intro small
  have ok : Sufficient c R (label c R V) core := by
    apply DisjointSupport.hide_units
    intro i hi
    have ge : (5 : Fin 7) ≤ i := (by decide : ∀ i : Fin 7, i ∉ core → 5 ≤ i) i hi
    have := g.desc 5 i ge
    have := g.pos i
    omega
  exact g.loss ((two_batch_of_sufficient ok).mono (by change 5 ≤ d+1; omega))

theorem Ordered.leading (o : Ordered c) : Capacity.Leading c 2 (c 1) [0,1] := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro i hi
    exact o.desc i 1 ((by decide : ∀ i : Fin 7, i ∈ [0,1] → i ≤ 1) i hi)
  intro i hi
  exact o.desc 1 i ((by decide : ∀ i : Fin 7, i ∉ [0,1] → 1 ≤ i) i hi)

theorem Hard.first (g : Hard c R V d) :
    (mass c core : Int) ≤ V + c 0 + c 1 + 1 := by
  apply Int.le_of_not_gt
  intro h
  let w := max 2 (R - (c 0 + c 1))
  have slack : V - 1 + ↑w < (↑([2,3,4].map c).sum : Int) := by
    have cap := g.cap
    simp only [mass,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h cap ⊢
    unfold w
    omega
  obtain ⟨Q,ok,len⟩ := ThirdPosition.fixed g.pos g.toOrdered.leading g.high
    (show w = max 2 (R - (c 0 + c 1)) from rfl)
    (W := [2,3,4]) (k := 3) (by decide) rfl (by decide) (by decide) slack g.tree
  exact g.loss ((two_batch_of_sufficient ok).mono len)

theorem Hard.pair (g : Hard c R V d) (hi : i ∈ core) (hj : j ∈ core) (ne : i ≠ j) :
    (mass c core : Int) ≤ V + c i + c j + 1 ∨
    c i + c j + (if d = 3 then c 4 else c 5) < R := by
  let W := (core.erase i).erase j
  have nd : core.Nodup := by decide
  have hj' := nd.mem_erase_iff.mpr (And.intro ne.symm hj)
  have nw : W.Nodup := (nd.erase i).erase j
  have len : W.length = 3 := by
    rw [show W = (core.erase i).erase j from rfl,List.length_erase_of_mem hj',
      List.length_erase_of_mem hi]; rfl
  have wi : i ∉ W := fun h => nd.not_mem_erase (((nd.erase i).mem_erase_iff.mp h).2)
  have wj : j ∉ W := (nd.erase i).not_mem_erase
  have sum : mass c core = c i + (c j + (W.map c).sum) := by
    unfold mass
    rw [Batch.list_mass c hi,Batch.list_mass c hj']
  have bound (u) (hu : u ∈ core) : c 4 ≤ c u :=
    g.desc u 4 ((by decide : ∀ u : Fin 7, u ∈ core → u ≤ 4) u hu)
  have bw (u) (hu : u ∈ W) : c 4 ≤ c u :=
    bound u (nd.mem_erase_iff.mp (((nd.erase i).mem_erase_iff.mp hu).2)).2
  have big := g.room
  let K := ((mass c core : Int)-R-V).toNat
  have cap := g.cap
  have eq : (↑(W.map c).sum : Int) - V = (↑R : Int) + K - c i - c j := by
    unfold K; omega
  have step (E : List (Fin 7)) (b : Nat) (clean : (i :: j :: E).Nodup)
      (size : E.length = d) (spare : 2 ≤ b) (room : ∀ p ∈ E, b ≤ c p) :
      (mass c core : Int) ≤ V + c i + c j + 1 ∨ c i + c j + b < R := by
    have depth := g.depth
    have out := reserve_interval g.pos g.high (Nat.le_trans big.1 (bound _ hi))
      (Nat.le_trans big.1 (bound _ hj)) clean size (by omega) (by omega)
      spare room nw len wi wj eq g.tree
    omega
  rcases g.depth with three | four'
  · rw [ite_eq_left three]
    exact step W (c 4) (by simp [ne,wi,wj,nw]) (len.trans three.symm) big.1 bw
  rw [ite_eq_right (by omega : d ≠ 3)]
  have f : (5 : Fin 7) ∉ core := by decide
  have ni : i ≠ 5 := fun e => f (e ▸ hi)
  have nj : j ≠ 5 := fun e => f (e ▸ hj)
  have wf : (5 : Fin 7) ∉ W :=
    fun h => f (nd.mem_erase_iff.mp (((nd.erase i).mem_erase_iff.mp h).2)).2
  refine step (5 :: W) (c 5) (by simp [ne,ni,nj,wi,wj,wf,nw])
    (by rw [List.length_cons,len,four']) (big.2 four') ?_
  intro k hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact Nat.le_refl _
  exact Nat.le_trans (g.desc 4 5 (by decide)) (bw k h)

#print axioms Hard.first
#print axioms Hard.pair

end Transfers.SevenTight
