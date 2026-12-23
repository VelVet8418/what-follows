import ThirdLower

/-!
# A fixed list from the two largest capacities

With threshold equal to the first total, a passing position outside
a leading pair needs capacity at least R minus that pair sum. A
suffix of unit capacities can always be omitted as well.
-/
namespace Transfers.ThirdPosition

variable {m R k a b w z : Nat} {c x : Row m} {v : Int}
variable {E W Q : List (Fin m)} {i j p : Fin m}

def Targets (c : Row m) (i j : Fin m) (w : Nat) :=
  (List.finRange m).filter (fun p => decide (p ≠ i ∧ p ≠ j ∧ w ≤ c p))

theorem target : p ∈ Targets c i j w ↔ p ≠ i ∧ p ≠ j ∧ w ≤ c p := by
  simp [Targets]

theorem all_nd (ij : i ≠ j) (c : Row m) (w : Nat) :
    (i :: j :: Targets c i j w).Nodup := by
  have nd : (Targets c i j w).Nodup := (List.nodup_finRange _).filter _
  simp [ij,target,nd]

theorem positions (lead : Capacity.Leading c 2 z [i,j])
    (hx : Feasible c R x) (yes : voteN c 3 k (↑R - 1) v x = true)
    (hp : 0 < x p) : R ≤ c i + c j + c p := by
  obtain ⟨⟨U,nu,lu,full⟩,_⟩ := voteN_true.mp yes
  have mem : p ∈ U := Decidable.byContradiction fun h =>
    (Nat.ne_of_gt hp) (Gap.outside_zero nu (by have := hx.2; omega) h)
  have small := OrderedGap.top_bound (A := U.erase p) lead.nd lead.hi lead.lo (nu.erase p)
    (by rw [List.length_erase_of_mem mem,lu,lead.len]; decide)
  have cap := mass_sum_le (U := U) (x := x) (y := c) (fun l _ => hx.1 l)
  rw [Batch.list_mass c mem] at cap
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at small
  omega

theorem ask_targets (pos : ∀ l, 0 < c l) (lead : Capacity.Leading c 2 z [i,j])
    (amount : w = max 2 (R - (c i + c j))) (k : Nat) (v : Int) :
    Sufficient c R (voteN c 3 k (↑R - 1) v) (i :: j :: Targets c i j w) := by
  have small (p) (miss : p ∉ i :: j :: Targets c i j w) : c p < w := by
    simp only [List.mem_cons,not_or] at miss
    exact Nat.lt_of_not_ge (fun big => miss.2.2 (target.mpr ⟨miss.1,miss.2.1,big⟩))
  by_cases unit : w = 2
  · exact DisjointSupport.hide_units (fun p hp => by have := small p hp; have := pos p; omega)
  have off (x) (hx : Feasible c R x) (yes : voteN c 3 k (↑R - 1) v x = true)
      (p) (hp : p ∉ i :: j :: Targets c i j w) : x p = 0 :=
    Nat.eq_zero_of_not_pos fun big => by
      have := positions lead hx yes big
      have := small p hp
      omega
  have nd := all_nd (show i ≠ j by simpa using lead.nd) c w
  have transfer (x y) (hx : Feasible c R x) (hy : Feasible c R y)
      (agree : Agree (i :: j :: Targets c i j w) x y)
      (yes : voteN c 3 k (↑R - 1) v x = true) : x = y := by
    have eq := hx.2
    rw [Batch.total_supported nd (off x hx yes),List.map_congr_left agree] at eq
    funext p
    by_cases h : p ∈ i :: j :: Targets c i j w
    · exact agree p h
    rw [off x hx yes _ h,Gap.outside_zero (x := y) nd (by rw [eq,hy.2]; exact Nat.le_refl _) h]
  intro x y hx hy agree
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    rw [← transfer x y hx hy agree yes]; exact yes
  intro yes
  rw [transfer y x hy hx (fun l h => (agree l h).symm) yes] at yes
  exact yes

theorem viable (nd : (i :: j :: E).Nodup) (hp : p ∈ E)
    (A : a ≤ c i) (B : b ≤ c j) (P : w ≤ c p) (sum : a+b+w = R)
    (nw : W.Nodup) (len : W.length = k) (hi : i ∉ W) (hj : j ∉ W)
    (slack : v + ↑w < (↑(W.map c).sum : Int)) :
    Feasible c R (triple i j a b w p) ∧
      voteN c 3 k (↑R - 1) v (triple i j a b w p) = true := by
  obtain ⟨noI,tail⟩ := List.nodup_cons.mp nd
  have ij : i ≠ j := fun eq => noI (by simp [eq])
  have ip : i ≠ p := fun eq => noI (by simp [eq,hp])
  have jp : j ≠ p := fun eq => (List.nodup_cons.mp tail).1 (eq.symm ▸ hp)
  have shape : [i,j,p].Nodup := by simp [ij,ip,jp]
  let x := triple i j a b w p
  have off (l) (hl : l ∉ [i,j,p]) : x l = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp [x,triple,hl.1,hl.2.1,hl.2.2]
  have full : ([i,j,p].map x).sum = R := by
    simpa [x,triple,ij.symm,ip.symm,jp.symm,Nat.add_assoc] using sum
  have hx : Feasible c R x := by
    refine ⟨?_,(Batch.total_supported shape off).trans full⟩
    intro l
    by_cases z : l ∈ [i,j,p]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl | rfl | rfl
      · simpa [x,triple] using A
      · simpa [x,triple,ij.symm] using B
      · simpa [x,triple,ip.symm,jp.symm] using P
    rw [off _ z]; exact Nat.zero_le _
  have bound : (W.map x).sum ≤ w := by
    have both : (i :: j :: W).Nodup := by simp [hi,hj,ij,nw]
    have ub := Batch.subtotal_le both x
    rw [hx.2] at ub
    simp only [List.map_cons,List.sum_cons,show x i = a by simp [x,triple],
      show x j = b by simp [x,triple,ij.symm]] at ub
    omega
  have balance := mass_other_sum (U := W) (x := x) (c := c) (fun l _ => hx.1 l)
  change Feasible c R x ∧ voteN c 3 k (↑R - 1) v x = true
  exact ⟨hx,voteN_true.mpr ⟨⟨[i,j,p],shape,rfl,by omega⟩,W,nw,len,by omega⟩⟩

#print axioms ask_targets
#print axioms viable

end Transfers.ThirdPosition
