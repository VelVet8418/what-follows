import SevenStarCases
namespace Transfers.SevenTight
open SevenSmall
set_option synthInstance.maxSize 4096
variable {R δ : Nat} {c x y : Row 7} {V : Int} {i j k : Col}

theorem same_full {Q : List Col} (nd : Q.Nodup)
    (hx : Feasible c R x) (hy : Feasible c R y) (same : Agree Q x y)
    (all : R ≤ mass x Q) : x = y := by
  unfold mass at all
  have allx : total x ≤ (Q.map x).sum := by rw [hx.2]; exact all
  have ally : total y ≤ (Q.map y).sum := by rw [hy.2,← List.map_congr_left same]; exact all
  funext l
  by_cases h : l ∈ Q
  · exact same l h
  rw [Gap.outside_zero nd allx h,Gap.outside_zero nd ally h]

theorem Star.pair_yes (g : Star c R V δ) (hy : Feasible c R y)
    (hi : i ∈ mid) (hj : j ∈ mid) (hk : k ∈ mid)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (off : y i = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0)
    (big : c j+c k+δ ≤ R-y 0+c 4) :
    label c R V y = true := by
  have clean := (by decide : ∀ j k : Col, j ∈ mid → k ∈ mid → j ≠ k → [0,j,k].Nodup)
    j k hj hk jk
  have zero (l) (hl : l ∉ [(0 : Col),j,k]) : y l = 0 := by
    have := (by decide : ∀ i j k : Col, i ∈ mid → j ∈ mid → k ∈ mid → i ≠ j →
      i ≠ k → j ≠ k → ∀ l : Col, l ∉ [0,j,k] → l = i ∨ l=4 ∨ l=5 ∨ l=6)
      i j k hi hj hk ij ik jk l hl
    rcases this with rfl|rfl|rfl|rfl <;> omega
  have sum := Batch.total_supported clean zero
  have total := hy.2
  have sub := Batch.subtotal_le (by decide : [(0 : Col)].Nodup) y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub
  have joint := g.joint
  have cap : mass c four = c 0+c i+c j+c k := by
    have perm := (by decide : ∀ i j k : Col, i ∈ mid → j ∈ mid → k ∈ mid → i ≠ j →
      i ≠ k → j ≠ k → (i=1 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=2) ∨
      (i=2 ∧ j=1 ∧ k=3) ∨ (i=2 ∧ j=3 ∧ k=1) ∨
      (i=3 ∧ j=1 ∧ k=2) ∨ (i=3 ∧ j=2 ∧ k=1)) i j k hi hj hk ij ik jk
    simp only [mass,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rcases perm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have nd := (by decide : ∀ i : Col, i ∈ mid → [0,i,4].Nodup) i hi
  refine voteN_true.mpr ⟨⟨[0,j,k],clean,rfl,by omega⟩,[0,i,4],nd,rfl,?_⟩
  simp only [other,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Star.match_long (g : Star c R V δ) (hx : Feasible c R x) (hy : Feasible c R y)
    (yes : label c R V x = true) (active : 0 < x 0) (empty : x 4 = 0)
    (long : x 0+c 4+c 5 < R) (hi : i ∈ mid) (focus : Interval c δ (R-x 0) i)
    (same : x 0 = y 0) (emp : y 4 = 0) (read : Agree [i,5,6] x y) :
    label c R V y = true := by
  rcases g.cases_long hx yes active empty long with ⟨l,hl,tail⟩|⟨j,hj,k,hk,jk,pair⟩
  · have eq := g.unique hi hl focus tail.1
    subst l
    have nd := (by decide : ∀ i : Col, i ∈ mid → [0,i,5,6].Nodup) i hi
    have all := tail.2.2.2
    have eq := same_full nd hx hy (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact same
      exact read t h) (by
      simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    rw [← eq]
    exact yes
  have bound (l) (hl : l ∈ mid) : c 4+c 5 < c l+δ := by
    have := g.desc l 3 ((by decide : ∀ l : Col, l ∈ mid → l ≤ 3) l hl)
    have := g.broad
    omega
  have upper := focus.2
  obtain ⟨lower,_,_,total⟩ := pair
  have ij : i ≠ j := by intro e; subst j; have := bound k hk; omega
  have ik : i ≠ k := by intro e; subst k; have := bound j hj; omega
  have nd := (by decide : ∀ j k : Col, j ∈ mid → k ∈ mid → j ≠ k → [0,j,k].Nodup)
    j k hj hk jk
  have full : Transfers.total x ≤ ([(0 : Col),j,k].map x).sum := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := hx.2
    omega
  have off (l) (hl : l ∈ [i,5,6]) : y l = 0 := by
    rw [← read l hl]
    apply Gap.outside_zero nd full
    exact (by decide : ∀ i j k : Col, i ∈ mid → j ∈ mid → k ∈ mid → i ≠ j → i ≠ k →
      ∀ l : Col, l ∈ [i,5,6] → l ∉ [0,j,k]) i j k hi hj hk ij ik l hl
  exact g.pair_yes hy hi hj hk ij ik jk
    ⟨off i (by simp),emp,off 5 (by simp),off 6 (by simp)⟩ (by omega)

#print axioms Star.match_long
end Transfers.SevenTight
