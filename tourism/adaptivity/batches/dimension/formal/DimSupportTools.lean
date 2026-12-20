import DimSupportBase

/-!
# Counting occupied positions on a partition
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


def cells (x : Row m) (Q : List (Fin m)) : Nat :=
  (Q.filter (fun a => decide (0 < x a))).length

theorem cells_perm {L : List (Fin m)} (pm : Q.Perm L) (x : Row m) :
    cells x Q = cells x L := (pm.filter _).length_eq

theorem cells_full (all : ∀ b ∈ Q, 0 < x b) : cells x Q = Q.length := by
  unfold cells
  rw [List.filter_eq_self.mpr (fun b h => decide_eq_true (all b h))]

theorem cells_empty (off : ∀ b ∈ Q, x b = 0) : cells x Q = 0 := by
  unfold cells
  rw [List.filter_eq_nil_iff.mpr (fun b h => by simp [off b h])]
  rfl

theorem cells_append {L : List (Fin m)} :
    cells x (Q ++ L) = cells x Q + cells x L := by simp [cells]

structure Single (x : Row m) (Q : List (Fin m)) (a : Fin m) (t s : Nat) : Prop where
  mem : a ∈ Q
  atA : x a = t
  away : ∀ b ∈ Q, b ≠ a → x b = s

theorem Single.data {t s : Nat} (one : Single x Q a t s) (nd : Q.Nodup) :
    (Q.map x).sum = t + (Q.length-1)*s ∧
    cells x Q = (if 0 < t then 1 else 0) + (if 0 < s then Q.length-1 else 0) := by
  have p := List.perm_cons_erase one.mem
  have away (b) (hb : b ∈ Q.erase a) : x b = s :=
    one.away b (List.mem_of_mem_erase hb) (nd.mem_erase_iff.mp hb).1
  have eq : (Q.erase a).map x = (Q.erase a).map (fun _ => s) := List.map_congr_left away
  have len := List.length_erase_of_mem one.mem
  refine ⟨?_,?_⟩
  · rw [(p.map x).sum_nat,List.map_cons,List.sum_cons,one.atA,eq,
      List.map_const',List.sum_replicate_nat,len]
  have tail : cells x (Q.erase a) = if 0 < s then Q.length - 1 else 0 := by
    split
    next pos => exact (cells_full fun b h => by rw [away b h]; exact pos).trans len
    next zero => exact cells_empty fun b h => by rw [away b h]; omega
  rw [cells_perm p x]
  change cells x ([a] ++ Q.erase a) = _
  rw [cells_append,tail]
  by_cases e : 0 < t <;> simp [cells,one.atA,e]

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem nd : (O ++ Y ++ J).Nodup := p.perm.nodup_iff.mpr (List.nodup_finRange m)
theorem ond : O.Nodup := (List.nodup_append.mp (List.nodup_append.mp p.nd).1).1
theorem ynd : Y.Nodup := (List.nodup_append.mp (List.nodup_append.mp p.nd).1).2.1
theorem jnd : J.Nodup := (List.nodup_append.mp p.nd).2.1

theorem oy (ha : a ∈ O) : a ∉ Y := fun ay =>
  (List.nodup_append.mp (List.nodup_append.mp p.nd).1).2.2 _ ha _ ay rfl
theorem oj (ha : a ∈ O) : a ∉ J := fun aj =>
  (List.nodup_append.mp p.nd).2.2 _ (List.mem_append.mpr (.inl ha)) _ aj rfl
theorem yj (ha : a ∈ Y) : a ∉ J := fun aj =>
  (List.nodup_append.mp p.nd).2.2 _ (List.mem_append.mpr (.inr ha)) _ aj rfl

theorem members (a) : a ∈ O ∨ a ∈ Y ∨ a ∈ J := by
  simpa only [List.mem_append,or_assoc] using p.perm.mem_iff.mpr (List.mem_finRange a)

theorem size : m = h + k := by
  have len := p.perm.length_eq
  rw [List.length_append,List.length_append,p.os,p.ys,List.length_finRange] at len
  have := p.js
  omega

theorem short : d < k := by
  have := List.length_pos_of_mem p.jj
  have := p.js
  have := p.ranks
  omega

theorem highO (ha : a ∈ O) : z i + 1 ≤ c a :=
  Nat.le_trans p.room (p.least a (List.mem_append.mpr (.inl ha)))

theorem highY (ha : a ∈ Y) : z i + 1 ≤ c a :=
  Nat.le_trans p.room (p.least a (List.mem_append.mpr (.inr ha)))

theorem ok : AdaptiveAtMost c R (voteN c h k u v) d := p.lim.tree.1

theorem assemble (f g l : Row m) :
    ∃ x, Agree O x f ∧ Agree Y x g ∧ Agree J x l := by
  refine ⟨mix O (mix Y l g) f,fun a ha => by simp [mix,ha],?_,?_⟩
  · intro a ha
    have no : a ∉ O := fun e => p.oy e ha
    simp [mix,no,ha]
  intro a ha
  have no : a ∉ O := fun e => p.oj e ha
  have ny : a ∉ Y := fun e => p.yj e ha
  simp [mix,no,ny]

theorem valid (fo : ∀ a ∈ O, x a ≤ c a) (fy : ∀ a ∈ Y, x a ≤ c a)
    (fj : ∀ a ∈ J, x a ≤ c a)
    (mass : (O.map x).sum + (Y.map x).sum + (J.map x).sum = R) :
    Feasible c R x := by
  constructor
  · intro a
    exact (p.members a).elim (fo a) fun h => h.elim (fy a) (fj a)
  unfold total
  rw [← (p.perm.map x).sum_nat,List.map_append,List.map_append,
    List.sum_append,List.sum_append,mass]

theorem count (x : Row m) :
    (Match.positives x).length = cells x O + cells x Y + cells x J := by
  change cells x (List.finRange m) = _
  rw [← cells_perm p.perm x,cells_append,cells_append]

theorem first_pass (hx : Feasible c R x) (num : (Match.positives x).length = h) :
    AboveN x h u := by
  refine ⟨_,Compact.positive_nd x,num,?_⟩
  rw [← Compact.covered,hx.2,p.first]
  omega

theorem first_fail (hx : Feasible c R x) (num : h < (Match.positives x).length) :
    voteN c h k u v x ≠ true := by
  intro yes
  obtain ⟨S,nd,len,big⟩ := (voteN_true.mp yes).1
  rw [p.first] at big
  have sub : Match.positives x ⊆ S := by
    intro a ha
    apply Decidable.byContradiction
    intro miss
    exact Nat.ne_of_gt (Compact.positive_mem.mp ha)
      (Compact.exhausted nd (by rw [hx.2]; omega) a miss)
  have := (Compact.positive_nd x).length_le_of_subset sub
  omega

theorem witness (hx : Feasible c R x) (small : v + 1 + (↑(Y.map x).sum : Int) ≤ ↑(Y.map c).sum) :
    AboveN (other c x) k v := by
  have := mass_other_sum (x := x) (c := c) (U := Y) (fun a _ => hx.1 a)
  exact ⟨Y,p.ynd,p.ys,by omega⟩

end Support

end Transfers.Dimension
