import HigherSeparated

/-!
# The full second witness and the first positive reply
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat}

def front (Y : List (Fin m)) (P : List (Fin m)) : Nat :=
  if seen Y P = [] then 1 else 0

def singleRule (Y S : List (Fin m)) (x : Row m) : Rule m :=
  fun P i => if i ∈ Y then front Y P else if i ∈ S then x i else 0

variable {c z x : Row m} {R h k d : Nat} {u v : Int}
  {O Y T Q S : List (Fin m)} {w a j : Fin m}

theorem front_hidden (ny : Y.Nodup) (nq : Q.Nodup) (two : 2 ≤ Y.length)
    (short : Q.length < Y.length) :
    ∃ a ∈ Y, (∀ P i L, Q = P ++ i :: L → i ∈ Y →
      (if i = a then 1 else 0) = front Y P) ∧ ∃ e ∈ Y, e ∉ Q ∧ e ≠ a := by
  have split (P i L) (eq : Q = P ++ i :: L) (iy : i ∈ Y) :
      seen Y Q = seen Y P ++ i :: seen Y L := by simp [seen,eq,iy]
  cases order : seen Y Q with
  | nil =>
    obtain ⟨a,ay,_⟩ := untouched (Q := []) ny (by simp; omega)
    obtain ⟨e,ey,ne⟩ := untouched (Q := [a]) ny (by simp; omega)
    refine ⟨a,ay,?_,e,ey,?_,fun h => ne (by simp [h])⟩
    · intro P i L eq iy
      have con := split P i L eq iy
      simp [order] at con
    intro eq
    have hit : e ∈ seen Y Q := mem_seen.mpr ⟨eq,ey⟩
    simp [order] at hit
  | cons a A =>
    have mem : a ∈ seen Y Q := by simp [order]
    obtain ⟨aq,ay⟩ := mem_seen.mp mem
    obtain ⟨e,ey,eq⟩ := untouched (Q := Q) ny short
    refine ⟨a,ay,?_,e,ey,eq,fun h => eq (h.symm ▸ aq)⟩
    intro P i L eq iy
    have con := order.symm.trans (split P i L eq iy)
    unfold front
    cases prior : seen Y P with
    | nil =>
      rw [prior,List.nil_append] at con
      simp [(List.cons.inj con).1]
    | cons b B =>
      rw [prior,List.cons_append] at con
      have ap : a ∈ P :=
        (mem_seen.mp (show a ∈ seen Y P by simp [prior,(List.cons.inj con).1])).1
      have nd : (P ++ i :: L).Nodup := eq ▸ nq
      have ia : i ≠ a := fun h => (List.nodup_append.mp nd).2.2
        a ap i List.mem_cons_self h.symm
      simp [ia]

namespace Critical

variable (p : Critical c z R h k d u v O Y w)
include p

theorem smaller (a) (ay : a ∉ Y) : c a+2 ≤ c w := by
  by_cases ao : a ∈ O
  · exact p.separated _ ao
  rw [p.unit a ao ay]
  exact p.three

theorem second_iff (hx : Feasible c R x) :
    AboveN (other c x) k v ↔ (Y.map x).sum ≤ 1 := by
  have cap := p.second
  have eq := mass_other_sum (U := Y) (x := x) (c := c) (fun a _ => hx.1 a)
  constructor
  · rintro ⟨T,nt,len,gt⟩
    have sub : T ⊆ Y := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨a,at',ay⟩ := missing bad
      have reverse : ¬ Y ⊆ T := fun h => ay
        ((same_size p.yd h (p.yl.trans len.symm)).symm.subset at')
      obtain ⟨b,by',bt⟩ := missing reverse
      have nd := List.nodup_cons.mpr
        ⟨show b ∉ T.erase a from fun e => bt (List.mem_of_mem_erase e),nt.erase a⟩
      have top := top_sum_le (x := c) p.yd p.smallest
        (fun i iy => by have := p.smaller i iy; omega) nd
        ((List.perm_cons_erase at').length_eq.symm.trans (len.trans p.yl.symm))
      have bound := mass_sum_le (U := T) (x := other c x) (y := c)
        (fun _ _ => Nat.sub_le ..)
      rw [List.map_cons,List.sum_cons] at top
      rw [cut_sum at' c] at bound
      have := p.smallest b by'
      have := p.smaller a ay
      omega
    have pm := same_size nt sub (len.trans p.yl.symm)
    rw [(pm.map (other c x)).sum_nat] at gt
    omega
  intro small
  exact ⟨Y,p.yd,p.yl,by omega⟩

theorem requires_positive (ns : S.Nodup) (len : S.length=d)
    (sep : ∀ a ∈ S, a ∉ Y) (fit : ∀ i ∈ S, 1 ≤ x i ∧ x i ≤ c i)
    (sum : (S.map x).sum+1=R) :
    Requires c R (voteN c h k u v) d S (singleRule Y S x) := by
  intro Q nq bound miss
  obtain ⟨a,sa,aq⟩ := missing miss
  have := p.short
  have := p.ranks
  have := p.lower
  obtain ⟨b,by',answers,e,ey,eq,eb⟩ := front_hidden p.yd nq
    (by rw [p.yl]; omega) (by rw [p.yl]; omega)
  have bs : b ∉ S := fun h => sep b h by'
  obtain ⟨y,hy,same,yb,off⟩ := put_one ns (fun i hi => (fit i hi).2) bs (p.pos b) sum
  have totalY : (Y.map y).sum = 1 :=
    (only_sum p.yd by' (fun i hi => off i (fun h => sep i h hi))).trans yb
  have first : AboveN y h u := by
    refine ⟨b :: S,List.nodup_cons.mpr ⟨bs,ns⟩,by rw [List.length_cons,len,p.rank],?_⟩
    rw [List.map_cons,List.sum_cons,yb,← List.map_congr_left same]
    have := p.first
    omega
  have yes := voteN_true.mpr (show PassN c h k u v y from
    ⟨first,(p.second_iff hy).mpr (by omega)⟩)
  have run : Follows (singleRule Y S x) Q y := by
    intro P i L q
    unfold singleRule
    by_cases iy : i ∈ Y
    · rw [ite_eq_left iy,← answers P i L q iy]
      by_cases ib : i = b
      · simp [ib,yb]
      simp [ib,off i (fun h => sep i h iy) ib]
    rw [ite_eq_right iy]
    by_cases si : i ∈ S
    · rw [ite_eq_left si,← same i si]
    rw [ite_eq_right si,off i si (fun e => iy (e.symm ▸ by'))]
  have ae : a ≠ e := fun h => sep a sa (h.symm ▸ ey)
  have positive : 0 < y a := by rw [← same a sa]; exact (fit a sa).1
  have ye := off e (fun h => sep e h ey) eb
  obtain ⟨r,hr,tr⟩ := Batch.move_unit hy ae positive (by rw [ye]; exact p.pos e)
  refine ⟨y,r,hy,hr,?_,run,Batch.transfer_agree tr aq eq⟩
  intro sameVote
  have low := (p.second_iff hr).mp (voteN_true.mp (sameVote.symm.trans yes)).2
  have delta := transfer_sum tr p.yd
  rw [ite_eq_left ey,ite_eq_right (sep a sa)] at delta
  omega

end Critical

end Transfers.Higher
