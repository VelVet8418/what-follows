import SevenWindowShape
namespace Transfers.SevenTight
open ThirdPosition
variable {R w : Nat} {c x y z : Row 7} {V : Int} {t k : Fin 7}

def rest : List (Fin 7) := [2,3,4,5,6]

theorem Ordered.ends (o : Ordered c) (far : c 0+c 2+c 5 < R)
    (hx : Feasible c R x) (yes : label c R V x = true)
    (miss : t ∉ core) (pos : 0 < x t) : 2 ≤ x 0 ∧ 2 ≤ x 1 := by
  obtain ⟨⟨W,nd,len,full⟩,_⟩ := voteN_true.mp yes
  have mem := present hx nd full pos
  have size : (W.erase t).length = 2 := by rw [List.length_erase_of_mem mem,len]
  obtain ⟨a,b,eq⟩ : ∃ a b, W.erase t = [a,b] := by
    generalize W.erase t = L at size ⊢
    match L with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at size
  have clean := nd.erase t
  rw [eq] at clean
  have ab : a ≠ b := by simpa using clean
  rw [Batch.list_mass x mem,eq] at full
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at full
  have small := Nat.le_trans (hx.1 t) (o.tail_le miss)
  have ub (i) := Nat.le_trans (hx.1 i) (o.desc 0 i (by omega))
  have ha := ub a
  have hb := ub b
  have first (i) (h : c 2 < x i) : i.val < 2 := by
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_le_of_gt h (Nat.le_trans (hx.1 i) (o.desc 2 i ge))
  have fa := first a (by omega)
  have fb := first b (by omega)
  have := o.pos 2
  have order : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem residual (hx : Feasible c R x) (eq : x 0+x 1+w=R) (pos : 0 < w) :
    ∃ k ∈ rest, 0 < x k := by
  apply Classical.byContradiction
  intro no
  have zero (k) (hk : k ∈ rest) : x k = 0 := Nat.eq_zero_of_not_pos fun h => no ⟨k,hk,h⟩
  have := hx.2
  have := total7 x
  have := zero 2 (by decide)
  have := zero 3 (by decide)
  have := zero 4 (by decide)
  have := zero 5 (by decide)
  have := zero 6 (by decide)
  omega

theorem concentrated (hx : Feasible c R x) (same : Agree [0,1] x z)
    (eq : z 0+z 1+w=R) (hk : k ∈ rest) (all : w ≤ x k) :
    x = triple 0 1 (z 0) (z 1) w k := by
  have pair := (by decide : ∀ k : Fin 7, k ∈ rest → k ≠ 0 ∧ k ≠ 1) k hk
  have clean := (by decide : ∀ k : Fin 7, k ∈ rest → [0,1,k].Nodup) k hk
  have sub := Batch.subtotal_le clean x
  have s0 := same 0 (by decide)
  have s1 := same 1 (by decide)
  have := hx.2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub
  funext i
  by_cases a : i = 0
  · subst i; simpa [triple] using s0
  by_cases b : i = 1
  · subst i; simpa [triple] using s1
  by_cases d : i = k
  · subst i; simp [triple,a,b]; omega
  have mass : total x ≤ ([(0 : Fin 7),1,k].map x).sum := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [Gap.outside_zero clean mass (by simp [a,b,d] : i ∉ [0,1,k])]
  simp [triple,a,b,d]

theorem pass_mass (hx : Feasible c R x) (yes : label c R V x = true)
    (eq : x 0+x 1+w=R) (a : 0 < x 0) (b : 0 < x 1)
    (hk : k ∈ rest) (positive : 0 < x k) : w ≤ x k := by
  have clean := (by decide : ∀ k : Fin 7, k ∈ rest → [0,1,k].Nodup) k hk
  have off (i) (hi : i ∉ [(0 : Fin 7),1,k]) : x i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    apply no_four hx yes (List.nodup_cons.mpr ⟨hi,clean⟩) rfl
    intro j hj
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl <;> assumption
  have h := Batch.total_supported clean off
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have := hx.2
  omega

#print axioms Ordered.ends
#print axioms concentrated
#print axioms pass_mass
end Transfers.SevenTight
