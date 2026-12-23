import SevenPairPlan
import SevenFan
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R δ z : Nat} {c x : Row 7} {V : Int} {i j k l : Col}

def mid : List Col := [1,2,3]

structure Star (c : Row 7) (R : Nat) (V : Int) (δ : Nat) : Prop extends Window c R V where
  gap : 1 ≤ δ
  small : δ ≤ c 5
  joint : (R : Int)+V = (mass c four : Int)+δ
  short : R ≤ c 0+δ+1
  far : c 1+c 2+c 5 < R

theorem Window.star (g : Window c R V) : ∃ δ, Star c R V δ := by
  rcases g.shape with h|⟨short,far⟩
  · exact False.elim (g.loss (g.toOrdered.single_plan h g.tree))
  let δ := ((R : Int)+V-mass c four).toNat
  have low := g.narrow g.low
  have up := g.upper
  have edge := g.pair (i:=0) (j:=4) (by decide) (by decide) (by decide)
  simp only [ite_eq_right (by decide : (4 : Nat) ≠ 3)] at edge
  have room := g.room.2 rfl
  have eq : (mass c core : Int) = (mass c four : Int)+c 4 := by
    simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  refine ⟨δ,g,?_,?_,?_,?_,far⟩ <;> unfold δ <;> omega

theorem Star.limits (g : Star c R V δ) (hi : i ∈ mid) :
    c 4 ≤ c i ∧ c i ≤ c 1 := by
  have h := (by decide : ∀ i : Col, i ∈ mid → 1 ≤ i ∧ i ≤ 4) i hi
  exact ⟨g.desc i 4 h.2,g.desc 1 i h.1⟩

theorem Star.ratio (g : Star c R V δ) (hi : i ∈ mid) (hk : k ∈ mid) (ik : i ≠ k) :
    c i+c k ≤ c 1+c 2 := by
  have h := (by decide : ∀ i k : Col, i ∈ mid → k ∈ mid → i ≠ k →
    (1 ≤ i ∧ 2 ≤ k) ∨ (2 ≤ i ∧ 1 ≤ k)) i k hi hk ik
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Nat.add_le_add (g.desc 1 i a) (g.desc 2 k b)
  have := g.desc 2 i a
  have := g.desc 1 k b
  omega

theorem Star.row (g : Star c R V δ) {u w : Nat}
    (hi : i ∈ mid) (hl : l ∈ core) (il : i ≠ l) (lz : l ≠ 0)
    (skip : k = l ∨ k = 5) (left : 2 ≤ u ∧ u ≤ c i) (right : 2 ≤ w ∧ w ≤ c k)
    (fits : u+w ≤ c 1+c 2) (enough : c i+c l+δ ≤ u+w+c 4) :
    Strong c R V 0 i k (R-u-w) u w := by
  have big := g.far
  have small := g.small
  have room := g.room.2 rfl
  have bottom := (g.limits hi).1
  have top := (core_leading g.toOrdered).hi _ hl
  have min' := g.desc 4 5 (by decide)
  have start := g.short
  have joint := g.joint
  have nd := (by decide : ∀ i k l : Col, i ∈ mid → l ∈ core → i ≠ l → l ≠ 0 →
    k = l ∨ k = 5 → [i,0,k].Nodup) i k l hi hl il lz skip
  have esc : k = l ∨ k ∉ core := by rcases skip with rfl|rfl <;> simp [core]
  have eq : (mass c core : Int) = (mass c four : Int)+c 4 := by
    simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨x,pass,heavy,xi,x0,xk⟩ := strong_row (R:=R) (V:=V) (B:=R-u-w) nd left
    (by omega) right (by omega) ((by decide : mid ⊆ core) hi) hl il esc (by omega)
  have swap (m : Col) : m ∈ [0,i,k] ↔ m ∈ [i,0,k] := by simp [or_comm,or_assoc]
  have clean : [(0 : Col),i,k].Nodup := by simp at nd ⊢; exact ⟨⟨Ne.symm nd.1.1,nd.2⟩,nd.1.2⟩
  exact ⟨x,⟨pass.feasible,pass.yes,clean,rfl,fun m h => pass.on _ ((swap m).mp h),
    fun m h => pass.off _ (fun a => h ((swap m).mpr a))⟩,
    fun m h => heavy _ ((swap m).mp h),x0,xi,xk⟩

theorem Star.tail_row (g : Star c R V δ) {u : Nat} (hi : i ∈ mid)
    (left : 2 ≤ u ∧ u ≤ c i) (enough : c i+δ ≤ u+c 5) (tail : k = 4 ∨ k = 5) :
    Strong c R V 0 i k (R-u-c 5) u (c 5) := by
  have := g.desc 2 5 (by decide)
  have := g.desc k 5 (by rcases tail with rfl|rfl <;> decide)
  have := g.room.2 rfl
  have := (g.limits hi).2
  exact g.row hi (l:=4) (by decide)
    ((by decide : ∀ i : Col, i ∈ mid → i ≠ 4) i hi) (by decide) tail left
    (by omega) (by omega) (by omega)

#print axioms Window.star
#print axioms Star.row
end Transfers.SevenTight
