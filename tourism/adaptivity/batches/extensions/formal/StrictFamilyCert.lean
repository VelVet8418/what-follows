import StrictEightCert
import FourShapes

/-!
# Four observations can be necessary in the whole three-parameter family

The fourth donor H holds just one unit. Moving it to A loses one unit
from the second peak. The other three moves create a fifth positive entry
in a row that may have at most four.
-/
namespace Transfers.Rounds.StrictFamily
open Four (row cases8 total8)
open Match (positives)

@[local simp] private theorem index2 : (2 : Fin 8).val = 2 := rfl
@[local simp] private theorem index3 : (3 : Fin 8).val = 3 := rfl
@[local simp] private theorem index4 : (4 : Fin 8).val = 4 := rfl
@[local simp] private theorem index5 : (5 : Fin 8).val = 5 := rfl
@[local simp] private theorem index6 : (6 : Fin 8).val = 6 := rfl
@[local simp] private theorem index7 : (7 : Fin 8).val = 7 := rfl

set_option maxHeartbeats 2000000

def book (p t e : Nat) : Game 8 :=
  ⟨row (12+2*p+t+e) (9+p+t+e) (9+p+t) (7+p+e) 4 2 2 1,
    17+2*p+t+e, 16+2*p+t+e, 24+3*p+2*t+2*e⟩

def yesRow (p t e : Nat) := row 0 0 (6+p+t) (6+p+e) 4 0 0 1
def noRow (p t e : Nat) := row 1 0 (6+p+t) (6+p+e) 4 0 0 0

variable (p t e : Nat)

theorem feasible : Feasible (book p t e).c (book p t e).R (yesRow p t e) := by
  constructor
  · intro i
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [book,yesRow,row] <;> omega
  rw [total8]
  change 0+0+(6+p+t)+(6+p+e)+4+0+0+1 = 17+2*p+t+e
  omega

theorem passes : (book p t e).f (yesRow p t e) = true := by
  apply voteN_true.mpr
  constructor
  · refine ⟨[2,3,4],by decide,rfl,?_⟩
    change (↑(16+2*p+t+e : Nat) : Int)-1 < ↑((6+p+t)+((6+p+e)+(4+0)) : Nat)
    omega
  refine ⟨[0,1,2],by decide,rfl,?_⟩
  change (↑(24+3*p+2*t+2*e : Nat) : Int)-1 <
    ↑((12+2*p+t+e-0)+((9+p+t+e-0)+((9+p+t-(6+p+t))+0)) : Nat)
  omega

theorem fails : (book p t e).f (noRow p t e) = false := by
  have second : other (book p t e).c (noRow p t e) =
      row (11+2*p+t+e) (9+p+t+e) 3 1 0 2 2 1 := by
    funext i
    rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [book,noRow,row,other] <;> omega
  cases h : (book p t e).f (noRow p t e)
  · rfl
  have high := (third_iff (by decide : 3 ≤ 8) _ _).mp (voteN_true.mp h).2
  rw [second] at high
  change 24+3*p+2*t+2*e ≤
    (push (11+2*p+t+e) (push (9+p+t+e) ⟨3,5,7⟩)).three at high
  simp only [push] at high
  omega

theorem sparse : SparseCert.Sparse (book p t e).c (book p t e).R (book p t e).f 4 :=
  SparseCert.with_slack (h := 3) (t := 1) (by simp [book]; omega)

private theorem need_pair {Q : List (Fin 8)}
    (cert : Certificate (book p t e).c (book p t e).R (book p t e).f (yesRow p t e) Q)
    (i j : Fin 8) (inset : i ∈ [2,3,4]) (outside : j ∈ [1,5,6]) : i ∈ Q ∨ j ∈ Q := by
  by_cases a : i ∈ Q
  · exact Or.inl a
  by_cases b : j ∈ Q
  · exact Or.inr b
  let x := yesRow p t e
  let S : List (Fin 8) := [2,3,4,7]
  have big : 2 ≤ x i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inset
    rcases inset with rfl|rfl|rfl <;> simp [x,yesRow,row] <;> omega
  have pos : ∀ k ∈ S, 0 < x k := by
    intro k hk
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> simp [x,yesRow,row] <;> omega
  have free : j ∉ S ∧ x j = 0 ∧ 0 < (book p t e).c j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at outside
    rcases outside with rfl|rfl|rfl <;> simp [S,x,book,yesRow,row] <;> omega
  have notin := free.1
  have zero := free.2.1
  have room := free.2.2
  have diff : i ≠ j := by intro eq; rw [eq] at big; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit (feasible p t e) diff
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) (by change x j + 1 ≤ _; omega)
  have pass := (cert y hy (Batch.transfer_agree tr a b)).symm.trans (passes p t e)
  have sub : j :: S ⊆ positives y := by
    intro k hk
    simp only [positives,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    rcases List.mem_cons.mp hk with rfl|hk
    · have := tr.gain
      omega
    by_cases eq : k = i
    · subst k
      have loss : x i = y i + 1 := tr.loss
      omega
    rw [← tr.off k eq (fun eq => notin (eq ▸ hk))]
    exact pos k hk
  have bound := (List.nodup_cons.mpr ⟨notin,by decide⟩).length_le_of_subset sub
  exact False.elim ((by decide : ¬5 ≤ 4) (Nat.le_trans bound (sparse p t e y hy pass)))

private theorem hit {Q : List (Fin 8)}
    (cert : Certificate (book p t e).c (book p t e).R (book p t e).f (yesRow p t e) Q) :
    7 ∈ Q ∨ 0 ∈ Q := by
  have h : Feasible (book p t e).c (book p t e).R (noRow p t e) := by
    constructor
    · intro i
      rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [book,noRow,row] <;> omega
    rw [total8]
    change 1+0+(6+p+t)+(6+p+e)+4+0+0+0 = 17+2*p+t+e
    omega
  by_cases a : 7 ∈ Q
  · exact Or.inl a
  by_cases b : 0 ∈ Q
  · exact Or.inr b
  have tr : Transfer 7 0 (yesRow p t e) (noRow p t e) := by
    refine ⟨by decide,rfl,rfl,?_⟩
    intro k left right
    rcases cases8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  have eq := cert _ h (Batch.transfer_agree tr a b)
  rw [passes,fails] at eq
  contradiction

private def pairId : Row 8 := row 0 1 2 3 1 3 2 0

private theorem pair_mem {Q : List (Fin 8)} (i j : Fin 8) (a : Nat)
    (hi : pairId i = a) (hj : pairId j = a) (hit : i ∈ Q ∨ j ∈ Q) :
    a ∈ Q.map pairId :=
  List.mem_map.mpr (hit.elim (fun h => ⟨i,h,hi⟩) (fun h => ⟨j,h,hj⟩))

theorem certificates (n : Nat) :
    CertificatesAtMost (book p t e).c (book p t e).R (book p t e).f n ↔ 4 ≤ n := by
  constructor
  · intro enough
    obtain ⟨Q,len,cert⟩ := enough _ (feasible p t e)
    have sub : [0,1,2,3] ⊆ Q.map pairId := by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact pair_mem 7 0 _ rfl rfl (hit p t e cert)
      · exact pair_mem 4 1 _ rfl rfl (need_pair p t e cert _ _ (by decide) (by decide))
      · exact pair_mem 2 6 _ rfl rfl (need_pair p t e cert _ _ (by decide) (by decide))
      exact pair_mem 3 5 _ rfl rfl (need_pair p t e cert _ _ (by decide) (by decide))
    have bound := (by decide : ([0,1,2,3] : List Nat).Nodup).length_le_of_subset sub
    rw [List.length_map] at bound
    exact Nat.le_trans bound len
  intro le x hx
  obtain ⟨q,len,cert⟩ := SparseCert.upper (sparse p t e) x hx
  exact ⟨q,Nat.le_trans len le,cert⟩

#print axioms certificates
end Transfers.Rounds.StrictFamily
