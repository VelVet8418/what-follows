import SliceBound
import GatesBoard

/-!
# Full first target with two disjoint peak witnesses

The second threshold is the strict cap v plus one. If fewer than
h+k capacities cannot reach the joint target, admissible first
supports describe the entire decision on feasible rows.
-/
namespace Transfers.DisjointSupport

open Gap

variable {m R h k b : Nat} {c x : Row m} {v : Int}
variable {E W A : List (Fin m)} {i : Fin m}

def Separated (c : Row m) (R h k : Nat) (v : Int) : Prop :=
  ∀ A : List (Fin m), A.Nodup → A.length < h+k → (↑(A.map c).sum : Int) ≤ ↑R + v

theorem of_top (lead : Capacity.Leading c (h+k-1) b E)
    (bound : (↑(E.map c).sum : Int) ≤ ↑R + v) : Separated c R h k v := by
  intro A nd len
  have := OrderedGap.top_bound lead.nd lead.hi lead.lo nd (by rw [lead.len]; omega)
  omega

structure Admissible (c : Row m) (R h k : Nat) (v : Int) (E : List (Fin m)) : Prop where
  nd : E.Nodup
  len : E.length = h
  room : R ≤ (E.map c).sum
  other_peak : ∃ W : List (Fin m), W.Nodup ∧ W.length = k ∧
    (∀ i ∈ E, i ∉ W) ∧ v < (↑(W.map c).sum : Int)

/-- The two given witnesses on the same row must be disjoint. -/
theorem apart (sep : Separated c R h k v) (hx : Feasible c R x)
    (ne : E.Nodup) (le : E.length = h) (full : R ≤ (E.map x).sum)
    (nw : W.Nodup) (lw : W.length = k) (high : v < (↑(W.map (other c x)).sum : Int)) :
    ∀ i ∈ E, i ∉ W := by
  let Z := W.filter (fun a => decide (a ∉ E))
  have mem (i) : i ∈ Z ↔ i ∈ W ∧ i ∉ E := by simp [Z]
  have nz : Z.Nodup := nw.filter _
  have nd := Gates.paired ne nz (fun i hi hz => ((mem i).mp hz).2 hi)
  have sub : Z ⊆ W := fun _ hz => ((mem _).mp hz).1
  have left : E ⊆ E ++ Z := fun _ hi => List.mem_append.mpr (.inl hi)
  have right : W ⊆ E ++ Z := by
    intro i hi
    by_cases he : i ∈ E
    · exact List.mem_append.mpr (.inl he)
    exact List.mem_append.mpr (.inr ((mem _).mpr ⟨hi,he⟩))
  have a := mass_sub ne left x
  have d := mass_sub nw right (other c x)
  have e := mass_other_sum (U := E ++ Z) (c := c) (x := x) (fun i _ => hx.1 i)
  have big : h+k ≤ (E ++ Z).length := by
    apply Nat.le_of_not_gt
    intro short
    have := sep _ nd short
    omega
  rw [List.length_append] at big
  intro i he hw
  exact ((mem i).mp (reverse_sub nz sub (by omega) hw)).2 he

theorem Admissible.small (ok : Admissible c R h k v E) (sep : Separated c R h k v)
    (na : A.Nodup) (sub : A ⊆ E) (short : A.length < h) : (A.map c).sum < R := by
  obtain ⟨W,nw,lw,disjoint,high⟩ := ok.other_peak
  have nd := Gates.paired na nw (fun i hi => disjoint i (sub hi))
  have := sep _ nd (by rw [List.length_append]; omega)
  rw [List.map_append,List.sum_append] at this
  omega

theorem Admissible.positive (ok : Admissible c R h k v E) (sep : Separated c R h k v)
    (hx : Feasible c R x) (off : ∀ j, j ∉ E → x j = 0) (hi : i ∈ E) : 0 < x i := by
  have ub := ok.small sep (ok.nd.erase i) (fun _ hj => List.mem_of_mem_erase hj)
    (by rw [List.length_erase_of_mem hi,← ok.len]; have := List.length_pos_of_mem hi; omega)
  have cap := mass_sum_le (U := E.erase i) (y := c) (x := x) (fun j _ => hx.1 j)
  have eq := hx.2
  rw [Batch.total_supported ok.nd off,Batch.list_mass x hi] at eq
  omega

/-- Once the first row is supported on E, every capacity-feasible
allocation of its prescribed total passes. -/
theorem Admissible.yes (ok : Admissible c R h k v E) (hx : Feasible c R x)
    (off : ∀ j, j ∉ E → x j = 0) :
    voteN c h k (↑R - 1) v x = true := by
  obtain ⟨W,nw,lw,disjoint,high⟩ := ok.other_peak
  have eq := hx.2
  rw [Batch.total_supported ok.nd off] at eq
  have same (j) (hj : j ∈ W) : other c x j = c j := by
    simp [other,off j (fun he => disjoint j he hj)]
  exact voteN_true.mpr ⟨⟨E,ok.nd,ok.len,by omega⟩,
    W,nw,lw,by rw [List.map_congr_left same]; exact high⟩

theorem support_iff (sep : Separated c R h k v) (hx : Feasible c R x) :
    voteN c h k (↑R - 1) v x = true ↔
      ∃ E, Admissible c R h k v E ∧ ∀ i, i ∈ E ↔ 0 < x i := by
  constructor
  · intro yes
    obtain ⟨⟨E,ne,le,first⟩,W,nw,lw,second⟩ := voteN_true.mp yes
    have big : R ≤ (E.map x).sum := by omega
    have disjoint := apart sep hx ne le big nw lw second
    have off (i) (hi : i ∉ E) : x i = 0 := outside_zero ne (hx.2 ▸ big) hi
    have room := mass_sum_le (U := E) (x := x) (y := c) (fun i _ => hx.1 i)
    have bound := mass_sum_le (U := W) (x := other c x) (y := c) (fun i _ => Nat.sub_le _ _)
    have ok : Admissible c R h k v E :=
      ⟨ne,le,by omega,W,nw,lw,disjoint,by omega⟩
    refine ⟨E,ok,fun i => ⟨fun hi => ok.positive sep hx off hi,?_⟩⟩
    intro pos
    exact Decidable.byContradiction fun miss => (Nat.ne_of_gt pos) (off i miss)
  rintro ⟨E,ok,mem⟩
  exact ok.yes hx fun i hi => Nat.eq_zero_of_not_pos (fun pos => hi ((mem i).mpr pos))

theorem Admissible.realize (ok : Admissible c R h k v E) (sep : Separated c R h k v) :
    ∃ x, Feasible c R x ∧ voteN c h k (↑R - 1) v x = true ∧
      ∀ i, i ∈ E ↔ 0 < x i := by
  obtain ⟨x,eq,cap,off⟩ := Batch.allocate_zeros ok.nd c R ok.room
  have hx : Feasible c R x := by
    refine ⟨?_,(Batch.total_supported ok.nd off).trans eq⟩
    intro i
    by_cases hi : i ∈ E
    · exact cap i hi
    rw [off i hi]
    exact Nat.zero_le _
  refine ⟨x,hx,ok.yes hx off,fun i => ⟨fun hi => ok.positive sep hx off hi,?_⟩⟩
  intro pos
  exact Decidable.byContradiction fun miss => (Nat.ne_of_gt pos) (off i miss)

#print axioms of_top
#print axioms apart
#print axioms Admissible.small
#print axioms support_iff
#print axioms Admissible.realize

end Transfers.DisjointSupport
