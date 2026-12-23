import SixWitness
import TotalCore
namespace Transfers.Six
open Batch

variable {m R v q h : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

structure Top (c : Row m) (r j a : Fin m) : Prop where
  ar : a ≠ r
  aj : a ≠ j
  ge : ∀ i, i ≠ r → i ≠ j → c i ≤ c a

theorem get_top (c : Row m) (size : 6 ≤ m) (r j : Fin m) : ∃ a, Top c r j a := by
  let U := (List.finRange m).filter fun i => decide (i ≠ r ∧ i ≠ j)
  have mem (i) : i ∈ U ↔ i ≠ r ∧ i ≠ j := by simp [U]
  obtain ⟨k,kr,kj,_⟩ := spare size r j j
  obtain ⟨a,ha,ge⟩ := ExactTotal.extreme c (fun x y => y ≤ x) (fun _ _ => Nat.le_total _ _)
    (fun ij jk => Nat.le_trans jk ij) (U := U) ⟨k,(mem k).mpr ⟨kr,kj⟩⟩
  exact ⟨a,((mem _).mp ha).1,((mem _).mp ha).2,fun i ir ij => ge i ((mem _).mpr ⟨ir,ij⟩)⟩

theorem Top.runner (top : Top c r j a) (size : 6 ≤ m) :
    ∃ b, b ≠ r ∧ b ≠ j ∧ b ≠ a ∧ ∀ i, i ≠ r → i ≠ j → i ≠ a → c i ≤ c b := by
  have _ar := top.ar
  obtain ⟨l,lr,lj,la⟩ := spare size r j a
  obtain ⟨b,hb,ge⟩ := ExactTotal.extreme c (fun x y => y ≤ x) (fun _ _ => Nat.le_total _ _)
    (fun ij jk => Nat.le_trans jk ij) (U := rest (List.finRange m) r j a)
    ⟨l,(mem_rest (List.nodup_finRange m)).mpr ⟨List.mem_finRange _,lr,lj,la⟩⟩
  obtain ⟨_,br,bj,ba⟩ := (mem_rest (List.nodup_finRange m)).mp hb
  exact ⟨b,br,bj,ba,fun i ir ij ia => ge i
    ((mem_rest (List.nodup_finRange m)).mpr ⟨List.mem_finRange _,ir,ij,ia⟩)⟩

def Quiet (c : Row m) (V : Int) (r : Fin m) (v : Nat) (j k : Fin m) : Prop :=
  ∃ W, Wit (base c r v) V W ∧ j ∉ W ∧ k ∉ W

theorem Pack.yes_iff (d : Pack c R r v j q k h x) :
    test c R V x = true ↔ AboveN (other c x) 3 V := by
  refine ⟨fun yes => (voteN_true.mp yes).2,fun high => voteN_true.mpr ⟨?_,high⟩⟩
  refine ⟨[r,j,k],by simp [d.jr.symm,d.kr.symm,d.jk],rfl,?_⟩
  have := d.sum
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d.xr,d.xj,d.xk]
  omega

theorem Pack.quiet (d : Pack c R r v j q k h x) (ok : Quiet c V r v j k) :
    test c R V x = true := by
  obtain ⟨W,w,mj,mk⟩ := ok
  apply d.yes_iff.mpr
  apply (w.mono (y := other c x) ?_).above
  intro i hi
  rw [d.idle (fun e => mj (e ▸ hi)) (fun e => mk (e ▸ hi))]
  exact Nat.le_refl _

theorem Pack.change (d : Pack c R r v j q k h x) (e : Pack c R r v j q a h y)
    (ka : k ≠ a) :
    other c x k + other c x a = other c y k + other c y a ∧
    (∀ l, l ≠ k → l ≠ a → other c x l = other c y l) := by
  constructor
  · rw [d.yk,d.idle e.jk.symm ka.symm,base_off _ _ e.kr,
        e.idle d.jk.symm ka,base_off _ _ d.kr,e.yk]
    have hk := d.ok.1 k
    have ha := e.ok.1 a
    rw [d.xk] at hk
    rw [e.xk] at ha
    omega
  intro l lk la
  by_cases lj : l = j
  · rw [lj,d.yj,e.yj]
  rw [d.idle lj lk,e.idle lj la]

theorem Pack.prefer (d : Pack c R r v j q k h x) (e : Pack c R r v j q a h y)
    (ka : k ≠ a) (le : c a ≤ c k) (yes : test c R V x = true) : test c R V y = true := by
  obtain ⟨joint,rest⟩ := d.change e ka
  apply e.yes_iff.mpr
  apply carry (d.yes_iff.mp yes) ka.symm (by omega) (.inr ?_) ?_
    (fun i ia ik => Nat.le_of_eq (rest i ik ia))
  · rw [d.idle e.jk.symm ka.symm,base_off _ _ e.kr,e.idle d.jk.symm ka,base_off _ _ d.kr]
    exact le
  rw [d.yk,e.idle d.jk.symm ka,base_off _ _ d.kr]
  omega

theorem Pack.exclude (d : Pack c R r v j q k h x) (e : Pack c R r v j q a h y)
    (ka : k ≠ a) (no : test c R V y ≠ true)
    {W : List (Fin m)} (w : Wit (other c x) V W) : k ∉ W := by
  obtain ⟨joint,rest⟩ := d.change e ka
  intro mem
  apply no
  apply e.yes_iff.mpr
  apply w.carry mem ka (Nat.le_of_eq joint) (.inl ?_) (fun i ik ia => Nat.le_of_eq (rest i ik ia))
  rw [d.yk,e.idle d.jk.symm ka,base_off _ _ d.kr]
  omega

#print axioms Pack.exclude
