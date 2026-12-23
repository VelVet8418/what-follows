import SevenWideThird
namespace Transfers.SevenTight
open SevenSmall ThirdPosition
variable {R w : Nat} {c x y z : Row 7} {V : Int} {i j k t : Col} {Q M : List Col}

structure Partition (Q M : List Col) : Prop where
  q : Q ⊆ core
  m : M ⊆ core
  cover : ∀ i ∈ core, i ∈ Q ∨ i ∈ M
  apart : ∀ i ∈ M, i ∉ Q
  count : Q.length+M.length = 5
  size : 1 ≤ M.length

def SolvesBranch (c : Row 7) (R : Nat) (V : Int) (Q M : List Col) (z : Row 7) : Prop :=
  ∃ B : List Col, B.length ≤ M.length ∧
    ∀ x y, Feasible c R x → Feasible c R y → Agree Q x z → Agree Q y z →
      Agree B x y → label c R V x = true → label c R V y = true

def CoversThird (c : Row 7) (V : Int) (M : List Col) (i j : Col) :=
  ∃ B : List Col, B.length ≤ M.length ∧ 5 ∈ B ∧ (2 ≤ c 6 → 6 ∈ B) ∧
    (∀ k ∈ M, c k = c 5+1 → (mass c core : Int) = V+c i+c j+1 → k ∈ B)

theorem Wide.pair_branch (g : Wide c R V) (p : Partition Q M)
    (e : Edge c V i j) (qi : i ∈ Q) (qj : j ∈ Q)
    (zi : 0 < z i) (zj : 0 < z j) (eq : z i+z j+w=R) (pos : 0 < w)
    (small : w ≤ c 5) (off : ∀ k ∈ Q, k ≠ i → k ≠ j → z k = 0)
    (cost : CoversThird c V M i j) : SolvesBranch c R V Q M z := by
  classical
  let L : List Col := 5 :: 6 :: M
  have out (k) (hk : k ∈ L) : k ∉ Q := by
    rcases List.mem_cons.mp hk with rfl|h
    · exact fun h => (by decide : (5 : Col) ∉ core) (p.q h)
    rcases List.mem_cons.mp h with rfl|h
    · exact fun h => (by decide : (6 : Col) ∉ core) (p.q h)
    exact p.apart _ h
  have nd (k) (hk : k ∈ L) : [i,j,k].Nodup := by
    have ik : i ≠ k := fun h => out k hk (h ▸ qi)
    have jk : j ≠ k := fun h => out k hk (h ▸ qj)
    simp [e.ne,ik,jk]
  have residual' (x) (hx : Feasible c R x) (ax : Agree Q x z) : ∃ k ∈ L, 0 < x k := by
    apply Classical.byContradiction
    intro no
    have zero (k) (hk : k ∉ [i,j]) : x k = 0 := by
      by_cases hq : k ∈ Q
      · simp at hk
        rw [ax k hq,off k hq hk.1 hk.2]
      have hl : k ∈ L := by
        by_cases hc : k ∈ core
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr ((p.cover k hc).resolve_left hq))))
        rcases (by decide : ∀ t : Col, t ∉ core → t=5 ∨ t=6) k hc with rfl|rfl <;> simp [L]
      exact Nat.eq_zero_of_not_pos (fun h => no ⟨k,hl,h⟩)
    have full := Batch.total_supported (by simp [e.ne] : [i,j].Nodup) zero
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at full
    have := hx.2
    have := ax i qi
    have := ax j qj
    omega
  have sum (x) (hx : Feasible c R x) (ax : Agree Q x z) (yes : label c R V x = true)
      (k) (hk : k ∈ L) (live : 0 < x k) : x k = w := by
    have := ax i qi
    have := ax j qj
    have zero (l) (miss : l ∉ [i,j,k]) : x l = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      apply no_four hx yes (List.nodup_cons.mpr ⟨miss,nd k hk⟩) rfl
      intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl|rfl <;> omega
    have full := Batch.total_supported (nd k hk) zero
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at full
    have := hx.2
    omega
  have single (x y) (hx : Feasible c R x) (hy : Feasible c R y)
      (ax : Agree Q x z) (ay : Agree Q y z) (k) (hk : k ∈ L)
      (a : x k = w) (b : w ≤ y k) : x = y := by
    have := ax i qi
    have := ax j qj
    have := ay i qi
    have := ay j qj
    have := hy.2
    have sub := Batch.subtotal_le (nd k hk) y
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub
    apply same_full (nd k hk) hx hy
    · intro l hl
      simp at hl
      rcases hl with rfl|rfl|rfl <;> omega
    simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  let f := fun k => decide (∃ x, Feasible c R x ∧ Agree Q x z ∧ label c R V x = true ∧ 0 < x k)
  have finish (B : List Col) (len : B.length ≤ M.length)
      (cover : ∀ k ∈ L, f k = true → k ∈ B) : SolvesBranch c R V Q M z := by
    refine ⟨B,len,?_⟩
    intro x y hx hy ax ay read yes
    obtain ⟨k,hk,live⟩ := residual' x hx ax
    have m := cover k hk (decide_eq_true ⟨x,hx,ax,yes,live⟩)
    have h := sum x hx ax yes k hk live
    rw [← single x y hx hy ax ay k hk h (by rw [← read k m,h]; exact Nat.le_refl _)]
    exact yes
  by_cases unit : w = 1
  · by_cases short : (L.filter f).length ≤ M.length
    · exact finish _ short (fun _ hk h => List.mem_filter.mpr ⟨hk,h⟩)
    let B := L.filter fun k => !(f k)
    have len : (L.filter f).length+B.length=M.length+2 := split_count L f
    have := p.size
    refine ⟨B,by omega,?_⟩
    intro x y hx hy ax ay read yes
    obtain ⟨k,hk,live⟩ := residual' y hy ay
    have ok : f k = true := by
      by_cases hit : f k = true
      · exact hit
      have m : k ∈ B := List.mem_filter.mpr ⟨hk,by simp [hit]⟩
      exact decide_eq_true ⟨x,hx,ax,yes,by rw [read k m]; exact live⟩
    obtain ⟨u,hu,au,pass,live'⟩ := of_decide_eq_true ok
    rw [← single u y hu hy au ay k hk (sum u hu au pass k hk live') (by omega)]
    exact pass
  obtain ⟨B,len,five,six,more⟩ := cost
  apply finish B len
  intro k hk h
  obtain ⟨x,hx,ax,yes,live⟩ := of_decide_eq_true h
  have val := sum x hx ax yes k hk live
  rcases List.mem_cons.mp hk with rfl|hk
  · exact five
  rcases List.mem_cons.mp hk with rfl|hk
  · exact six (by have := hx.1 6; omega)
  have := ax i qi
  have := ax j qj
  have ik : i ≠ k := fun h => p.apart _ hk (h ▸ qi)
  have jk : j ≠ k := fun h => p.apart _ hk (h ▸ qj)
  obtain ⟨a,b⟩ := g.third e hx yes (p.m hk) ik jk (by omega) (by have := e.hi; omega) (by omega)
  exact more k hk a b

#print axioms Wide.pair_branch
end Transfers.SevenTight
