import SupportBound

/-!
# A two-parameter eight-column family at equality

Two triples can overlap. If they do, their union has exactly the five
largest capacities. The first row must fill both positions in the
first triple outside the second. Reduce the test to ten unrestricted
triples and eighteen (triple, fully occupied pair) alternatives.
-/
namespace Transfers.Eight

abbrev Cell := Fin 8
abbrev Block := List Cell

def base : Row 8 := fun i => [9,7,7,6,3,2,2,1][i.val]'i.isLt
def slope : Row 8 := fun i => [2,1,1,1,0,0,0,0][i.val]'i.isLt
def extra : Row 8 := fun i => [1,1,1,0,0,0,0,0][i.val]'i.isLt
def stretch (t z : Nat) (x g h : Row 8) : Row 8 := fun i => x i + g i * t + h i * z
def cap (t z : Nat) := stretch t z base slope extra
def OK (t z : Nat) (x : Row 8) := Feasible (cap t z) (13+2*t+z) x
noncomputable def result (t z : Nat) := voteN (cap t z) 3 3 (12+2*(t : Int)+z) (18+3*(t : Int)+2*z)

theorem sum_stretch (I : Block) (t z : Nat) (x g h : Row 8) :
    (I.map (stretch t z x g h)).sum = (I.map x).sum + (I.map g).sum * t + (I.map h).sum * z := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,stretch]
    omega

def plain : List Block :=
  [[0,4,5], [0,4,6], [0,4,7], [0,5,6], [1,3,5], [1,3,6], [1,3,7], [2,3,5], [2,3,6], [2,3,7]]

def locked : List (Block × Block) :=
  [([0,1,3],[1,3]), ([0,1,4],[1,4]), ([0,1,4],[0,4]),
   ([0,2,3],[2,3]), ([0,2,4],[2,4]), ([0,2,4],[0,4]),
   ([0,3,4],[3,4]), ([0,3,4],[0,4]), ([1,2,3],[2,3]),
   ([1,2,3],[1,3]), ([1,2,4],[2,4]), ([1,2,4],[1,4]),
   ([1,3,4],[3,4]), ([1,3,4],[1,4]), ([1,3,4],[1,3]),
   ([2,3,4],[3,4]), ([2,3,4],[2,4]), ([2,3,4],[2,3])]

def Good (t z : Nat) (x : Row 8) : Prop :=
  (∃ I ∈ plain, 13 + 2*t + z ≤ (I.map x).sum) ∨
  ∃ w ∈ locked, 13 + 2*t + z ≤ (w.1.map x).sum ∧ (w.2.map x).sum = (w.2.map (cap t z)).sum

def choose (k : Nat) : Block → List Block
  | [] => if k = 0 then [[]] else []
  | i :: t => choose k t ++
    (if k = 0 then [] else (choose (k-1) t).map (i :: ·))

theorem chosen {u w : Block} (sub : u.Sublist w) :
    u ∈ choose u.length w := by
  induction sub with
  | slnil => simp [choose]
  | cons a _ ih => rw [choose]; exact List.mem_append_left _ ih
  | cons_cons a _ ih =>
    rw [choose,List.length_cons,ite_eq_right (by omega)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

private def pool (n : Nat) : List Block :=
  (choose 3 (List.finRange 8)).filter fun I => decide (n ≤ (I.map base).sum)

private def Limit (n d e : Nat) : Prop :=
  ∀ I ∈ choose 3 (List.finRange 8), (I.map base).sum < n →
    (I.map slope).sum ≤ d ∧ (I.map extra).sum ≤ e

private theorem limits : Limit 13 2 1 ∧ Limit 19 3 2 := by
  unfold Limit
  decide +kernel

private theorem normal {t z : Nat} {x : Row 8} {n d e : Nat} {U : Block} (limit : Limit n d e)
    (nd : U.Nodup) (len : U.length = 3)
    (bound : ∀ i, x i ≤ cap t z i) (enough : n + d*t + e*z ≤ (U.map x).sum) :
    ∃ V ∈ pool n, V.Nodup ∧ n + d*t + e*z ≤ (V.map x).sum := by
  let V := (List.finRange 8).filter fun i => decide (i ∈ U)
  have sub : V.Sublist (List.finRange 8) := List.filter_sublist
  have nv := sub.nodup (List.nodup_finRange _)
  have perm : V.Perm U := by
    rw [List.perm_ext_iff_of_nodup nv nd]
    intro i
    simp [V]
  have length : V.length = 3 := perm.length_eq.trans len
  have large : n + d*t + e*z ≤ (V.map x).sum := by rwa [(perm.map x).sum_nat]
  have pick : V ∈ choose 3 (List.finRange 8) := length ▸ chosen sub
  refine ⟨V,List.mem_filter.mpr ⟨pick,decide_eq_true ?_⟩,nv,large⟩
  have h := Nat.le_trans large (mass_sum_le (fun i _ => bound i))
  rw [cap,sum_stretch] at h
  by_cases low : (V.map base).sum < n
  · have := Nat.mul_le_mul_right t (limit V pick low).1
    have := Nat.mul_le_mul_right z (limit V pick low).2
    omega
  omega

private def rest (I J : Block) := I.filter fun i => decide (i ∉ J)

private theorem reduced : ∀ I ∈ pool 13, ∀ J ∈ pool 19,
    ((rest I J).map slope).sum + (J.map slope).sum ≤ 5 ∧
    ((rest I J).map extra).sum + (J.map extra).sum ≤ 3 ∧
    (32 ≤ ((rest I J).map base).sum + (J.map base).sum →
      I ∈ plain ∨ (I,rest I J) ∈ locked) := by
  decide +kernel

private theorem separate : ∀ I ∈ plain, I.Nodup ∧ I.length = 3 ∧
    ∃ J ∈ pool 19, J.length = 3 ∧ (I ++ J).Nodup ∧
      19 ≤ (J.map base).sum ∧ 3 ≤ (J.map slope).sum ∧ 2 ≤ (J.map extra).sum := by
  decide +kernel

private theorem overlap : ∀ w ∈ locked, w.1.Nodup ∧ w.1.length = 3 ∧
    ∃ J ∈ pool 19, J.length = 3 ∧ (w.2 ++ J).Nodup ∧
      32 ≤ (w.2.map base).sum + (J.map base).sum ∧
      5 ≤ (w.2.map slope).sum + (J.map slope).sum ∧
      3 ≤ (w.2.map extra).sum + (J.map extra).sum := by
  decide +kernel

private theorem tight : ∀ I ∈ pool 13, ∀ J ∈ pool 19,
    (I,rest I J) ∈ locked → ((rest I J).map base).sum + (J.map base).sum ≤ 32 := by
  decide +kernel

private theorem second {t z : Nat} {x : Row 8} {P J : Block} (ok : OK t z x)
    (len : J.length = 3) (nd : (P ++ J).Nodup)
    (big : 32 + 5*t + 3*z ≤ (P.map x).sum + (J.map (cap t z)).sum) :
    AboveN (other (cap t z) x) 3 (18+3*(t : Int)+2*z) := by
  have ub := Batch.subtotal_le nd x
  rw [List.map_append,List.sum_append,ok.2] at ub
  have fit := mass_other_sum (U := J) (c := cap t z) (x := x) (fun i _ => ok.1 i)
  exact ⟨J,(List.nodup_append.mp nd).2.1,len,by omega⟩

theorem classify {t z : Nat} {x : Row 8} (ok : OK t z x) : result t z x = true ↔ Good t z x := by
  rw [result,voteN_true]
  constructor
  · rintro ⟨⟨U,nu,lu,hu⟩,V,nv,lv,hv⟩
    obtain ⟨I,hi,ni,a⟩ := normal (t := t) (z := z) (x := x) limits.1 nu lu ok.1 (by omega)
    rw [Nat.one_mul] at a
    obtain ⟨J,hj,_,b⟩ := normal (t := t) (z := z) (x := other (cap t z) x) limits.2 nv lv
      (fun _ => Nat.sub_le _ _) (by omega)
    have sub : I ⊆ rest I J ++ J := by
      intro i h
      by_cases j : i ∈ J <;> simp [rest,h,j]
    have le := Gap.mass_sub ni sub x
    rw [List.map_append,List.sum_append] at le
    have fit := mass_other_sum (U := J) (c := cap t z) (x := x) (fun i _ => ok.1 i)
    have bound := mass_sum_le (U := rest I J) (x := x) (y := cap t z) (fun i _ => ok.1 i)
    obtain ⟨weight,more,reduce⟩ := reduced I hi J hj
    have growth := Nat.mul_le_mul_right t weight
    have another := Nat.mul_le_mul_right z more
    rw [Nat.add_mul] at growth another
    rw [cap] at b
    rw [cap,sum_stretch] at fit bound
    rcases reduce (by omega) with plainOK | lock
    · exact .inl ⟨I,plainOK,a⟩
    have := tight I hi J hj lock
    exact .inr ⟨(I,rest I J),lock,a,by dsimp; rw [cap,sum_stretch]; omega⟩
  rintro (⟨I,hi,a⟩ | ⟨w,hw,a,eq⟩)
  · obtain ⟨ni,li,J,_,lj,nd,b,d,e⟩ := separate I hi
    have := Nat.mul_le_mul_right t d
    have := Nat.mul_le_mul_right z e
    exact ⟨⟨I,ni,li,by omega⟩,second ok lj nd (by rw [cap,sum_stretch]; omega)⟩
  obtain ⟨ni,li,J,_,lj,nd,b,d,e⟩ := overlap w hw
  have growth := Nat.mul_le_mul_right t d
  have another := Nat.mul_le_mul_right z e
  rw [Nat.add_mul] at growth another
  refine ⟨⟨w.1,ni,li,by omega⟩,second ok lj nd ?_⟩
  rw [eq,cap,sum_stretch,sum_stretch]
  omega

#print axioms classify

end Transfers.Eight
