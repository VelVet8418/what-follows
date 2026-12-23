import TotalReply

/-!
# The k+1 leading capacities

Let b be the smallest of the leading capacities and s the slack in the
second threshold against the top k capacities. Every second witness must
use all positions whose capacity exceeds b+s. These mandatory positions
can carry at most s first-row units in total.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {U W : List (Fin m)} {g : Game m} {i j : Fin m}
  {a v : Nat} {x : Row m}

theorem choose_top (c : Row m) (nd : U.Nodup) (n : Nat) (fits : n ≤ U.length) :
    ∃ I, I.Nodup ∧ I.length = n ∧ I ⊆ U ∧
      ∀ i ∈ I, ∀ j ∈ U, j ∉ I → c j ≤ c i := by
  let before := fun i j : Fin m => decide (c j ≤ c i)
  let l := U.mergeSort before
  have trans (i j k : Fin m) : before i j = true → before j k = true →
      before i k = true := by
    simp only [before,decide_eq_true_iff]
    exact fun ij jk => Nat.le_trans jk ij
  have compare (i j : Fin m) : (before i j || before j i) = true := by
    simp only [before,Bool.or_eq_true,decide_eq_true_iff]
    exact Nat.le_total _ _
  have ordered : l.Pairwise (fun i j => c j ≤ c i) := by
    simpa only [before,decide_eq_true_iff] using List.pairwise_mergeSort (le := before) trans compare U
  have perm : l.Perm U := List.mergeSort_perm _ _
  refine ⟨l.take n,(List.take_sublist _ _).nodup (perm.symm.nodup nd),
    List.length_take_of_le (by rw [perm.length_eq]; exact fits),
    fun _ h => perm.mem_iff.mp (List.mem_of_mem_take h),?_⟩
  intro i hi j hj miss
  have mem := perm.mem_iff.mpr hj
  rw [← List.take_append_drop n l] at mem
  exact ordered.rel_of_mem_take_of_mem_drop hi ((List.mem_append.mp mem).resolve_left miss)

theorem extreme (c : Row m) (lt : Nat → Nat → Prop) (all : ∀ i j, lt i j ∨ lt j i)
    (trans : ∀ {i j k}, lt i j → lt j k → lt i k) (pop : ∃ i, i ∈ U) :
    ∃ i ∈ U, ∀ j ∈ U, lt (c i) (c j) := by
  induction U with
  | nil => simp at pop
  | cons i U ih =>
    by_cases more : ∃ j, j ∈ U
    · obtain ⟨j,hj,small⟩ := ih more
      rcases all (c i) (c j) with h | h
      · refine ⟨i,List.mem_cons_self,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (all _ _).elim id id
        exact trans h (small k hk)
      refine ⟨j,List.mem_cons_of_mem i hj,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      exact small k hk
    refine ⟨i,List.mem_cons_self,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (all _ _).elim id id
    exact False.elim (more ⟨j,hj⟩)

structure Core (g : Game m) where
  C : List (Fin m)
  p : Fin m
  s : Nat
  nd : C.Nodup
  len : C.length = g.k + 1
  mem : p ∈ C
  high : ∀ i ∈ C, g.c p ≤ g.c i
  low : ∀ i, i ∉ C → g.c i ≤ g.c p
  balance : (↑(C.map g.c).sum : Int) = ↑(g.c p) + g.v + 1 + ↑s

private theorem best (nd : U.Nodup) (len : U.length = g.k+1) (hi : i ∈ U)
    (high : ∀ j ∈ U, g.c i ≤ g.c j) (low : ∀ j, j ∉ U → g.c j ≤ g.c i)
    (nw : W.Nodup) (size : W.length = g.k) :
    (W.map g.c).sum + g.c i ≤ (U.map g.c).sum := by
  have dom (j) (hj : j ∈ U.erase i) := high j (List.mem_of_mem_erase hj)
  have outside (j) (hj : j ∉ U.erase i) : g.c j ≤ g.c i := by
    by_cases eq : j = i
    · rw [eq]; exact Nat.le_refl _
    exact low j fun h => hj (nd.mem_erase_iff.mpr ⟨eq,h⟩)
  have bound := top_sum_le (nd.erase i) dom outside nw
    (by rw [List.length_erase_of_mem hi,len,size]; omega)
  rw [Batch.list_mass g.c hi]
  omega

theorem core_exists (h : g.Good x) : Nonempty (Core g) := by
  obtain ⟨C,nd,len,_,sorted⟩ := choose_top g.c (List.nodup_finRange m) (g.k+1)
    (by rw [List.length_finRange]; exact g.room)
  obtain ⟨p,mem,high⟩ := extreme (U := C) g.c (· ≤ ·) Nat.le_total Nat.le_trans
    (List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega)))
  have low (i) (miss : i ∉ C) := sorted p mem i (List.mem_finRange i) miss
  obtain ⟨W,nw,size,hit⟩ := (voteN_true.mp h.yes).2
  have := best (g := g) nd len mem high low nw size
  have := mass_other_sum (U := W) (fun i _ => h.ok.1 i)
  exact ⟨C,p,((↑(C.map g.c).sum : Int) - ↑(g.c p) - g.v - 1).toNat,
    nd,len,mem,high,low,by omega⟩

namespace Core

variable (d : Core g)

def b := g.c d.p
def X := d.C.filter fun i => decide (d.b + d.s < g.c i)
def Y := d.C.filter fun i => decide (g.c i ≤ d.b + d.s)
def u (i : Fin m) := if d.b + d.s < g.c i then d.s else g.c i

theorem xmem : i ∈ d.X ↔ i ∈ d.C ∧ d.b + d.s < g.c i := by simp [X]
theorem ymem : i ∈ d.Y ↔ i ∈ d.C ∧ g.c i ≤ d.b + d.s := by simp [Y]
theorem nx : d.X.Nodup := List.filter_sublist.nodup d.nd
theorem ny : d.Y.Nodup := List.filter_sublist.nodup d.nd

theorem split (hi : i ∈ d.C) : i ∈ d.X ∨ i ∈ d.Y := by
  simp only [d.xmem,d.ymem,hi,true_and]
  exact Nat.lt_or_ge _ _

theorem point : d.p ∈ d.Y := d.ymem.mpr ⟨d.mem,by unfold b; omega⟩

theorem ux (hi : i ∈ d.X) : d.u i = d.s := ite_eq_left (d.xmem.mp hi).2
theorem uy (hi : i ∈ d.Y) : d.u i = g.c i := ite_eq_right (Nat.not_lt_of_ge (d.ymem.mp hi).2)
theorem ordinary (hi : i ∉ d.C) : d.u i = g.c i := by
  have h : g.c i ≤ d.b := d.low i hi
  simp [u,show ¬ d.b + d.s < g.c i by omega]

theorem cap (i : Fin m) : d.u i ≤ g.c i := by unfold u; split <;> omega

theorem forces (nw : W.Nodup) (size : W.length = g.k)
    (hit : g.v < (↑(W.map (other g.c x)).sum : Int)) (ok : g.OK x) :
    d.X ⊆ W ∧ (W.map x).sum ≤ d.s := by
  have := mass_other_sum (U := W) (fun i _ => ok.1 i)
  have := best (g := g) d.nd d.len d.mem d.high d.low nw size
  have bal := d.balance
  refine ⟨?_,by omega⟩
  intro i hi
  apply Decidable.byContradiction
  intro miss
  have huge := (d.xmem.mp hi).2
  unfold b at huge
  have le := top_sum_le d.nd d.high d.low (List.nodup_cons.mpr ⟨miss,nw⟩)
    (by rw [List.length_cons,size,d.len])
  rw [List.map_cons,List.sum_cons] at le
  omega

theorem bound (h : g.Good x) (i) : x i ≤ d.u i := by
  by_cases hi : i ∈ d.C
  · rcases d.split hi with a | a
    · obtain ⟨W,nw,size,hit⟩ := (voteN_true.mp h.yes).2
      obtain ⟨sub,limit⟩ := d.forces nw size hit h.ok
      rw [d.ux a]
      exact Nat.le_trans (Batch.cell_le_mass x (sub a)) limit
    rw [d.uy a]; exact h.ok.1 i
  rw [d.ordinary hi]; exact h.ok.1 i

theorem not_both (h : g.Good x) (hi : i ∈ d.X) (hj : j ∈ d.X) (ne : i ≠ j)
    (sum : x i + x j = g.R) : g.R ≤ d.s := by
  obtain ⟨W,nw,size,hit⟩ := (voteN_true.mp h.yes).2
  obtain ⟨sub,limit⟩ := d.forces nw size hit h.ok
  have le := Gap.mass_sub (U := [i,j]) (by simp [ne]) (V := W)
    (by simp [sub hi,sub hj]) x
  simp [sum] at le
  omega

/-- A second witness entirely among the leading positions. -/
theorem second (ok : g.OK x) (hi : i ∈ d.C)
    (small : g.c i + ((d.C.erase i).map x).sum ≤ g.c d.p + d.s) :
    AboveN (other g.c x) g.k g.v := by
  refine ⟨d.C.erase i,d.nd.erase _,by rw [List.length_erase_of_mem hi,d.len]; omega,?_⟩
  have := mass_other_sum (U := d.C.erase i) (fun j _ => ok.1 j)
  have bal := d.balance
  rw [Batch.list_mass g.c hi] at bal
  omega

theorem alone (ok : g.OK x) (zero : ∀ i ∈ d.C, x i = 0) :
    AboveN (other g.c x) g.k g.v := by
  apply d.second ok d.mem
  rw [Gap.mass_const (a := 0) (fun _ h => zero _ (List.mem_of_mem_erase h))]
  omega

theorem accept (ne : i ≠ j) (sum : a + v = g.R) (hi : a ≤ d.u i)
    (hj : j ∉ d.C) (fit : v ≤ g.c j) : g.Good (pair i a j v) := by
  have ok := Game.pair_ok ne sum (Nat.le_trans hi (d.cap i)) fit
  refine ⟨ok,Game.pair_yes ne sum ?_⟩
  by_cases sub : i ∈ d.C
  · have empty (l) (hl : l ∈ d.C.erase i) : pair i a j v l = 0 := by
      obtain ⟨li,lc⟩ := d.nd.mem_erase_iff.mp hl
      exact off li (fun e => hj (e ▸ lc))
    have zero : ((d.C.erase i).map (pair i a j v)).sum = 0 := by
      rw [Gap.mass_const empty,Nat.mul_zero]
    rcases d.split sub with h | h
    · rw [d.ux h] at hi
      apply d.second ok d.mem
      have le := Gap.mass_sub (d.nd.erase d.p)
        (V := d.C) (fun _ e => List.mem_of_mem_erase e) (pair i a j v)
      rw [Batch.list_mass _ sub,left,zero] at le
      omega
    have := (d.ymem.mp h).2
    unfold b at this
    apply d.second ok sub
    omega
  apply d.alone ok
  intro l hl
  exact off (fun e => sub (e ▸ hl)) (fun e => hj (e ▸ hl))

#print axioms forces
#print axioms bound
#print axioms accept

end Core
end Transfers.ExactTotal
