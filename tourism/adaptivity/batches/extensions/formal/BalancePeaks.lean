import BalanceOne
import CompactCosts
import TopTools
import RankBound
import BatchFacts

/-!
# One decisive column and a full prefix loss

Rank two on the first row, rank p on the other. Arbitrary R ≥ 3,
arbitrary large capacities ≥ 2R−1 and at least two unit positions.
The p large columns may all be different.
-/
namespace Transfers.Balance
variable {m : Nat}

structure Example (c : Row m) (R : Nat) (H : List (Fin m)) (b : Fin m) : Prop where
  three : 3 ≤ R
  two : 2 ≤ H.length
  nd : H.Nodup
  large : ∀ j ∈ H, 2*R ≤ c j+1
  middle : c b+1 = R
  small : ∀ j, j ∉ H → j ≠ b → c j = 1
  units : ∃ j l, j ≠ l ∧ j ∉ H ∧ l ∉ H ∧ j ≠ b ∧ l ≠ b

noncomputable def decidePeak (c : Row m) (R : Nat) (H : List (Fin m)) :=
  voteN c 2 H.length ((R : Int)-1) (((H.map c).sum : Int)-2)

namespace Example
variable {c x : Row m} {R : Nat} {H : List (Fin m)} {b : Fin m}
  (ex : Example c R H b)
include ex

theorem outside : b ∉ H := by
  intro h
  have := ex.large b h
  have := ex.middle
  have := ex.three
  omega

theorem split_capacity (i : Fin m) : i ∈ H ↔ c b < c i := by
  have := ex.middle
  have := ex.three
  constructor
  · intro h
    have := ex.large _ h
    omega
  intro lt
  by_cases mem : i ∈ H
  · exact mem
  have ne : i ≠ b := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
  have := ex.small _ mem ne
  omega

theorem second (hx : Feasible c R x) :
    AboveN (other c x) H.length (((H.map c).sum : Int)-2) ↔ (H.map x).sum ≤ 1 := by
  have bal := mass_other_sum (U := H) (fun i _ => hx.1 i)
  have low (i) (hi : i ∈ H) : c b ≤ other c x i := by
    have le := total_eq_partial_add (show [i].Nodup by simp) x
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at le
    have := ex.large _ hi
    have := ex.middle
    have := hx.2
    unfold other
    omega
  have small (i) (hi : i ∉ H) : other c x i ≤ c b := by
    have := Nat.le_of_not_gt (fun gt => hi ((ex.split_capacity i).mpr gt))
    exact Nat.le_trans (Nat.sub_le _ _) this
  constructor
  · rintro ⟨W,nd,len,high⟩
    have := top_sum_le ex.nd low small nd len
    omega
  intro le
  exact ⟨H,ex.nd,rfl,by omega⟩

theorem classify (hx : Feasible c R x) :
    decidePeak c R H x = true ↔ x b = c b := by
  rw [decidePeak,voteN_true,PassN,above_two_iff,ex.second hx]
  have middle := ex.middle
  have three := ex.three
  constructor
  · rintro ⟨⟨i,j,ne,gt⟩,low⟩
    have tiny (a) (ha : a ≠ b) : x a ≤ 1 := by
      by_cases mem : a ∈ H
      · exact Nat.le_trans (Batch.cell_le_mass _ mem) low
      exact Nat.le_trans (hx.1 a) (Nat.le_of_eq (ex.small a mem ha))
    have := hx.1 b
    by_cases hi : i = b
    · subst i
      have := tiny j ne.symm
      omega
    have := tiny i hi
    by_cases hj : j = b
    · subst j
      omega
    have := tiny j hj
    omega
  intro full
  have pos : ∃ i, i ≠ b ∧ 0 < x i := by
    apply Classical.byContradiction
    intro none
    have off (i) (hi : i ∉ [b]) : x i = 0 := by
      exact Nat.eq_zero_of_not_pos fun h => none ⟨i,by simpa using hi,h⟩
    have eq := Compact.supported (show [b].Nodup by simp) off
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at eq
    have := hx.2
    omega
  obtain ⟨i,ne,h⟩ := pos
  have le := total_eq_partial_add (List.nodup_cons.mpr ⟨ex.outside,ex.nd⟩) x
  rw [List.map_cons,List.sum_cons,hx.2] at le
  exact ⟨⟨i,b,ne,by omega⟩,by omega⟩

theorem enough {Q : List (Fin m)} (mem : b ∈ Q) :
    Sufficient c R (decidePeak c R H) Q := by
  intro x y hx hy agree
  rw [Bool.eq_iff_iff,ex.classify hx,ex.classify hy,agree b mem]

theorem mixed : ZeroMixed c R b (decidePeak c R H) := by
  obtain ⟨j,l,jl,jh,lh,jb,lb⟩ := ex.units
  let row (a : Nat) : Row m := fun t =>
    if t = b then c b-a else if t = j then 1 else if t = l then a else 0
  have nd : [b,j,l].Nodup := by simp [Ne.symm jb,Ne.symm lb,jl]
  have middle := ex.middle
  have three := ex.three
  have ok (a : Nat) (ha : a ≤ 1) : Feasible c R (row a) := by
    constructor
    · intro k
      by_cases eb : k = b
      · simp [row,eb]
      by_cases ej : k = j
      · simp [row,ej,jb,ex.small j jh jb]
      by_cases el : k = l
      · simpa [row,el,lb,Ne.symm jl,ex.small l lh lb] using ha
      simp [row,eb,ej,el]
    have empty (i) (hi : i ∉ [b,j,l]) : row a i = 0 := by
      simp at hi
      simp [row,hi]
    rw [Compact.supported nd empty]
    simp [row,jb,lb,Ne.symm jl]
    omega
  refine ⟨row 0,row 1,ok 0 (by decide),ok 1 (by decide),?_,?_⟩
  · intro eq
    have yes := (ex.classify (ok 0 (by decide))).mpr (by simp [row])
    rw [eq,ex.classify (ok 1 (by decide))] at yes
    simp [row] at yes
    omega
  intro i big
  have hi := (ex.split_capacity i).mpr big
  have ib : i ≠ b := fun e => ex.outside (e ▸ hi)
  have ij : i ≠ j := fun e => jh (e ▸ hi)
  have il : i ≠ l := fun e => lh (e ▸ hi)
  simp [row,ib,ij,il]

theorem costs :
    let f := decidePeak c R H
    (∀ n, CertificatesAtMost c R f n ↔ 1 ≤ n) ∧ AdaptiveMinimum c R f 1 ∧
    TwoBatchMinimum c R f 1 ∧ Minimum c R f 1 ∧
    ∀ order : List (Fin m), order.Perm (List.finRange m) →
      order.Pairwise (fun i j => c j ≤ c i) → PrefixMinimum c R f order (H.length+1) := by
  dsimp only
  have one : Sufficient c R (decidePeak c R H) [b] := ex.enough List.mem_cons_self
  obtain ⟨x,y,hx,hy,diff,zero⟩ := ex.mixed
  have cert (n) : CertificatesAtMost c R (decidePeak c R H) n ↔ 1 ≤ n := by
    constructor
    · intro ok
      obtain ⟨Q,len,forces⟩ := ok x hx
      by_cases eq : Q = []
      · subst Q
        exact False.elim (diff (forces y hy (by simp [Agree])))
      have := List.length_pos_iff.mpr eq
      omega
    exact fun h z hz => ⟨[b],h,fun w hw => one z w hz hw⟩
  have adapt : AdaptiveMinimum c R (decidePeak c R H) 1 :=
    ⟨adaptive_of_sufficient one,fun n ok => (cert n).mp (certificates_of_adaptive ok)⟩
  refine ⟨cert,adapt,⟨two_batch_of_sufficient one,fun n ok => adapt.2 n (adaptive_of_two_batch ok)⟩,
    ⟨fun _ ok => adapt.2 _ (adaptive_of_sufficient ok),[b],one,rfl⟩,?_⟩
  intro order perm sorted
  have pos (i) : 0 < c i := by
    have := ex.middle
    have := ex.three
    by_cases hi : i ∈ H
    · have := ex.large _ hi
      omega
    by_cases eq : i = b
    · subst i
      omega
    rw [ex.small i hi eq]
    decide
  constructor
  · have full := prefix_sufficient_of_order pos (Nat.le_refl 2) ex.two perm sorted adapt.1
    rw [Nat.max_eq_right ex.two,Nat.add_comm] at full
    exact full
  intro n works
  apply Nat.le_of_not_gt
  intro short
  apply diff
  apply works _ _ hx hy
  intro j hj
  by_cases mem : j ∈ H
  · have eq := zero j ((ex.split_capacity j).mp mem)
    exact eq.1.trans eq.2.symm
  have outside : ∃ a ∈ H, a ∉ order.take n := by
    apply Classical.byContradiction
    intro none
    have sub : H ⊆ order.take n := by
      intro a ha
      exact Classical.byContradiction fun miss => none ⟨a,ha,miss⟩
    have := (List.nodup_cons.mpr ⟨mem,ex.nd⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨hj,sub⟩)
    rw [List.length_cons,List.length_take] at this
    omega
  obtain ⟨a,ha,miss⟩ := outside
  have mem := perm.mem_iff.mpr (List.mem_finRange a)
  rw [← List.take_append_drop n order] at mem
  have le := sorted.rel_of_mem_take_of_mem_drop hj ((List.mem_append.mp mem).resolve_left miss)
  have large := (ex.split_capacity a).mp ha
  have eq := zero j (Nat.lt_of_lt_of_le large le)
  exact eq.1.trans eq.2.symm

#print axioms classify
#print axioms mixed
#print axioms costs

end Example
end Transfers.Balance
