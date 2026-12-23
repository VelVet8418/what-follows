import SupportSix
namespace Transfers.Six
open Batch

variable {m R v : Nat} {c x y : Row m} {r j k l : Fin m}
variable {f : Row m → Bool} {p : Nat → Fin m} {next : Nat → Tree m}

def Branch (c : Row m) (R : Nat) (f : Row m → Bool)
    (r : Fin m) (v : Nat) (k : Fin m) (p : Nat → Fin m) :=
  ∀ x y, Feasible c R x → Feasible c R y → x r = v → y r = v →
    x k = y k → x (p (x k)) = y (p (x k)) → f x = f y

def GoodBranch (c : Row m) (R : Nat) (f : Row m → Bool)
    (r : Fin m) (v : Nat) :=
  ∃ Q, List.length Q ≤ 3 ∧ ∀ x y, Feasible c R x → Feasible c R y →
    x r = v → y r = v → Agree Q x y → f x = f y

def head (r : Fin m) : Tree m → Fin m
  | .leaf _ => r
  | .ask i _ => i

private theorem one (t : Tree m) (len : (t.path x).length ≤ 1)
    (eq : x (head r t) = y (head r t)) : t.eval x = t.eval y := by
  cases t with
  | leaf _ => rfl
  | ask j next =>
    change x j = y j at eq
    rw [Tree.eval,Tree.eval,← eq]
    rw [Tree.path,List.length_cons] at len
    cases hn : next (x j) with
    | leaf _ => rfl
    | ask _ _ =>
      rw [hn,Tree.path,List.length_cons] at len
      omega

theorem extract (sol : (Tree.ask r next).Solves c R f)
    (depth : (Tree.ask r next).Within c R 3) (v : Nat) :
    ∃ k p, Branch c R f r v k p := by
  have run (x : Row m) (hx : Feasible c R x) (xr : x r = v) :
      (next v).eval x = f x ∧ ((next v).path x).length ≤ 2 := by
    have go := sol _ hx
    have len := depth _ hx
    rw [Tree.eval,xr] at go
    rw [Tree.path,List.length_cons,xr] at len
    exact ⟨go,by omega⟩
  cases nt : next v with
  | leaf _ =>
    refine ⟨r,fun _ => r,?_⟩
    intro x y hx hy xr yr _ _
    rw [← (run x hx xr).1,← (run y hy yr).1,nt,Tree.eval,Tree.eval]
  | ask k more =>
    refine ⟨k,fun w => head r (more w),?_⟩
    intro x y hx hy xr yr eq last
    have len := (run x hx xr).2
    rw [nt,Tree.path,List.length_cons] at len
    rw [← (run x hx xr).1,← (run y hy yr).1,nt,Tree.eval,Tree.eval,← eq]
    exact one (r := r) _ (by omega) last

theorem Branch.accept (run : Branch c R f r v k p) (xr : x r = v)
    (hx : Feasible c R x) (yes : f x = true) :
    Accept c R f [r,k,p (x k)] x := by
  intro y hy same
  exact (run x y hx hy xr ((same r (by simp)).symm.trans xr)
    (same k (by simp)) (same _ (by simp))).symm.trans yes

def Large (c : Row m) (R : Nat) (r j : Fin m) : Prop :=
  ∀ k l, k ≠ r → k ≠ j → l ≠ r → l ≠ j → k ≠ l → c r + c k + c l < R

theorem spare (size : 6 ≤ m) (r j k : Fin m) : ∃ l, l ≠ r ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨l,_,out⟩ := untouched (Q := [r,j,k]) (List.nodup_finRange m)
    (by simp; omega)
  exact ⟨l,by simpa using out⟩

theorem must_read (tight : Tight R f) (pos : ∀ i, 0 < c i) (size : 6 ≤ m)
    (large : Large c R r j) (run : Branch c R f r v k p) (kr : k ≠ r) (kj : k ≠ j)
    (hx : Feasible c R x) (xr : x r = v) (pk : x k > 0) (yes : f x = true) :
    p (x k) = j := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨l,lr,lj,lk,hit⟩ : ∃ l, l ≠ r ∧ l ≠ j ∧ l ≠ k ∧ p (x k) ∈ [r,k,l] := by
    by_cases e : p (x k) ∈ [r,k]
    · obtain ⟨l,lr,lj,lk⟩ := spare size r j k
      exact ⟨l,lr,lj,lk,by simp at e; rcases e with h|h <;> simp [h]⟩
    simp at e
    exact ⟨_,e.1,miss,e.2,by simp⟩
  have acc : Accept c R f [r,k,l] x := by
    intro y hy same
    apply run.accept xr hx yes y hy
    intro i hi
    apply same
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all only [List.mem_cons,true_or,or_true]
  have small := capacity_three tight pos size kr.symm lr.symm lk.symm hx acc (by simp) pk
  exact Nat.not_le_of_gt (large k l kr kj lr lj lk.symm) small

theorem large_batch (tight : Tight R f) (pos : ∀ i, 0 < c i) (size : 6 ≤ m)
    (large : Large c R r j) (sol : (Tree.ask r next).Solves c R f)
    (depth : (Tree.ask r next).Within c R 3) : TwoBatchAtMost c R f 4 := by
  apply two_batch_iff.mpr
  refine ⟨[r,j],?_⟩
  intro x hx
  obtain ⟨k,p,run⟩ := extract sol depth (x r)
  by_cases known : k ∈ [r,j]
  · refine ⟨[p (x k)],by simp,?_⟩
    intro y z hy hz ay az same
    apply run y z hy hz (ay r (by simp)) (az r (by simp)) ((ay k known).trans (az k known).symm)
    rw [ay k known]
    exact same _ (by simp)
  simp at known
  refine ⟨[k,p 0],by simp,?_⟩
  intro y z hy hz ay az same
  have yr := ay r (by simp)
  have zr := az r (by simp)
  have eq := same k (by simp)
  by_cases zero : y k = 0
  · apply run y z hy hz yr zr eq
    rw [zero]
    exact same _ (by simp)
  by_cases hit : p (y k) = j
  · apply run y z hy hz yr zr eq
    rw [hit]
    exact (ay j (by simp)).trans (az j (by simp)).symm
  have fy : f y ≠ true := fun yes => hit (must_read tight pos size large run
    known.1 known.2 hy yr (by omega) yes)
  have fz : f z ≠ true := fun yes => hit (by
    rw [eq]
    exact must_read tight pos size large run known.1 known.2 hz zr (by omega) yes)
  simp_all

theorem branches_batch (all : ∀ x, Feasible c R x → GoodBranch c R f r (x r)) :
    TwoBatchAtMost c R f 4 := by
  apply two_batch_iff.mpr
  refine ⟨[r],?_⟩
  intro x hx
  obtain ⟨Q,len,ok⟩ := all x hx
  exact ⟨Q,by simp; omega,fun y z hy hz ay az => ok y z hy hz (ay r (by simp)) (az r (by simp))⟩

#print axioms large_batch
