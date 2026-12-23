import SixTightTree
import TotalBudget
import BatchFamily

namespace Transfers.Six
open Batch
variable {m R D B S : Nat} {c : Row m} {r j i : Fin m} {U V : Int}
variable {f : Row m → Bool} {next : Nat → Tree m}

theorem nothing (no : ∀ x, Feasible c R x → f x ≠ true) : TwoBatchAtMost c R f D := by
  apply two_batch_iff.mpr
  refine ⟨[],fun _ _ => ⟨[],Nat.zero_le _,?_⟩⟩
  intro x y hx hy _ _ _
  exact Bool.eq_iff_iff.mpr ⟨fun h => False.elim (no x hx h),fun h => False.elim (no y hy h)⟩

theorem absent (size : m = 6) (zero : c i = 0) : TwoBatchAtMost c R f 4 := by
  obtain ⟨a,ai,_,_⟩ := spare (show 6 ≤ m by omega) i i i
  let Q := ((List.finRange m).erase i).erase a
  have works : Sufficient c R f Q := by
    apply sufficient_iff_covers.mpr
    rintro k l ⟨x,y,hx,hy,tr,_⟩
    have ki : k ≠ i := by
      intro eq; subst k
      have := hx.1 i
      have := tr.loss
      omega
    have li : l ≠ i := by
      intro eq; subst l
      have := hy.1 i
      have := tr.gain
      omega
    by_cases e : k = a
    · have la : l ≠ a := e ▸ tr.distinct.symm
      exact .inr ((List.mem_erase_of_ne la).mpr
        ((List.mem_erase_of_ne li).mpr (List.mem_finRange _)))
    exact .inl ((List.mem_erase_of_ne e).mpr
      ((List.mem_erase_of_ne ki).mpr (List.mem_finRange _)))
  apply (two_batch_of_sufficient works).mono
  unfold Q
  rw [List.length_erase_of_mem ((List.mem_erase_of_ne ai).mpr (List.mem_finRange a)),
    List.length_erase_of_mem (List.mem_finRange i),List.length_finRange,size]
  omega

/-- Only depth three, positive capacities and a nontrivial root query require analysis. -/
theorem reduce (size : m = 6) (ok : AdaptiveAtMost c R f D)
    (main : ∀ (r : Fin m) (next : Nat → Tree m), (∀ i, 0 < c i) →
      (Tree.ask r next).Solves c R f → (Tree.ask r next).Within c R 3 →
      TwoBatchAtMost c R f 4) : TwoBatchAtMost c R f (D+1) := by
  by_cases low : D ≤ 2
  · exact (depth_two ok low).mono (by omega)
  by_cases high : D ≥ 4
  · exact ExactTotal.ask_all_but_one (by omega) (by omega)
  have eq : D = 3 := by omega
  subst D
  by_cases empty : ∃ i, c i = 0
  · obtain ⟨i,zero⟩ := empty
    exact absent size zero
  have pos : ∀ i, 0 < c i := fun i => Nat.pos_of_ne_zero (fun h => empty ⟨i,h⟩)
  obtain ⟨t,sol,len⟩ := ok
  cases t with
  | leaf b =>
    apply two_batch_iff.mpr
    exact ⟨[], fun _ _ => ⟨[],Nat.zero_le _, fun x y hx hy _ _ _ =>
      (sol x hx).symm.trans (sol y hy)⟩⟩
  | ask r next => exact main r next pos sol len

theorem dual (balance : R+S=total c) (ok : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    AdaptiveAtMost c S (voteN c 3 3 V U) D := by
  obtain ⟨t,sol,dep⟩ := ok
  have alt (tree : Tree m) : ∃ a : Tree m, ∀ x, a.eval x = tree.eval (other c x) ∧
      a.path x = tree.path (other c x) := by
    induction tree with
    | leaf b => exact ⟨.leaf b,fun _ => ⟨rfl,rfl⟩⟩
    | ask i next ih =>
      refine ⟨.ask i (fun n => Classical.choose (ih (c i - n))),?_⟩
      intro x
      obtain ⟨out,path⟩ := Classical.choose_spec (ih (other c x i)) x
      exact ⟨out,congrArg (List.cons i) path⟩
  have lift (x : Row m) (hx : Feasible c S x) : Feasible c R (other c x) := by
    have := other_feasible hx
    rwa [show total c-S=R by omega] at this
  obtain ⟨a,run⟩ := alt t
  refine ⟨a,?_,?_⟩
  · intro x hx
    rw [(run x).1,sol _ (lift x hx),Bool.eq_iff_iff,voteN_true,voteN_true,PassN,PassN,other_other hx]
    exact and_comm
  intro x hx
  rw [(run x).2]
  exact dep _ (lift x hx)

theorem tight_first (size : m = 6) (large : ↑R-1 ≤ U)
    (ok : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  by_cases eq : ↑R-1=U
  · subst U
    exact reduce size ok (fun _ _ pos sol dep => tight_tree size pos sol dep)
  apply nothing
  intro x hx yes
  obtain ⟨W,nd,_,hi⟩ := (voteN_true.mp yes).1
  have := subtotal_le nd x
  have := hx.2
  omega

theorem tight (size : m = 6) (large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V)
    (ok : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  rcases large with high|high
  · exact tight_first size high ok
  by_cases bound : R ≤ total c
  · have balance := Nat.add_sub_of_le bound
    exact (reverse_two_batch balance).mpr (tight_first size high (dual balance ok))
  apply nothing
  intro x hx _
  have le : total x ≤ total c := sum_mono x c _ (fun i _ => hx.1 i)
  have := hx.2
  omega

/-- Either row must collect its whole total. All capacities, including zeros,
    and all integer caps for the other row are permitted. -/
theorem tight_gap (size : m = 6) (large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V)
    (ha : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 U V) B) : D ≤ B ∧ B ≤ D+1 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (tight size large ha.1)⟩

#print axioms tight
#print axioms tight_gap
