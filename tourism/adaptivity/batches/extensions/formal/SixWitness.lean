import SixRaise
namespace Transfers.Six
open Batch
variable {m : Nat} {i j a b t : Fin m} {x y : Row m} {V : Int} {W : List (Fin m)}

structure Wit (x : Row m) (V : Int) (W : List (Fin m)) : Prop where
  nd : W.Nodup
  len : W.length = 3
  high : V < ↑(W.map x).sum

theorem Wit.above (w : Wit x V W) : AboveN x 3 V := ⟨W,w.nd,w.len,w.high⟩

theorem triple (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (high : V < ↑(x i + x a + x b)) :
    AboveN x 3 V := by
  refine ⟨[i,a,b],by simp [ia,ib,ab],rfl,?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Wit.split (w : Wit x V W) (hi : i ∈ W) :
    ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ a ∈ W ∧ b ∈ W ∧
      (W.map x).sum = x i + x a + x b := by
  have h := List.perm_cons_erase hi
  have nd := h.nodup w.nd
  have len := h.length_eq.symm.trans w.len
  have sub := h.symm.subset
  have sum := (h.map x).sum_nat
  generalize W.erase i = L at nd len sub sum
  match L with
  | [a,b] =>
    simp at nd
    refine ⟨a,b,nd.1.1,nd.1.2,nd.2,sub (by simp),sub (by simp),?_⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sum
    omega
  | [] | [_] | _::_::_::_ => simp at len

theorem sum_mono (x y : Row m) (W : List (Fin m)) (le : ∀ i ∈ W, x i ≤ y i) :
    (W.map x).sum ≤ (W.map y).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le i (by simp)) (ih (fun j hj => le j (by simp [hj])))

theorem Wit.mono (w : Wit x V W) (le : ∀ i ∈ W, x i ≤ y i) : Wit y V W := by
  have := sum_mono x y W le
  have := w.high
  exact ⟨w.nd,w.len,by omega⟩

/-- A witness containing i survives a two-coordinate change if the pair sum
    and the best available replacement for i are not reduced. -/
theorem Wit.carry (w : Wit x V W) (hi : i ∈ W) (_ij : i ≠ j)
    (joint : x i + x j ≤ y i + y j) (best : x i ≤ y i ∨ x i ≤ y j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k ≤ y k) : AboveN y 3 V := by
  obtain ⟨a,b,ia,ib,ab,_,_,sum⟩ := w.split hi
  have hv := w.high
  by_cases aj : a = j
  · subst a
    have := rest b ib.symm ab.symm
    exact triple ia ib ab (by omega)
  by_cases bj : b = j
  · subst b
    have := rest a ia.symm ab
    exact triple ia ib ab (by omega)
  have := rest a ia.symm aj
  have := rest b ib.symm bj
  rcases best with le|le
  · exact triple ia ib ab (by omega)
  exact triple (Ne.symm aj) (Ne.symm bj) ab (by omega)

theorem carry (h : AboveN x 3 V) (ij : i ≠ j)
    (joint : x i + x j ≤ y i + y j) (best : x i ≤ y i ∨ x i ≤ y j)
    (gain : x j ≤ y j) (rest : ∀ k, k ≠ i → k ≠ j → x k ≤ y k) :
    AboveN y 3 V := by
  obtain ⟨W,nd,len,high⟩ := h
  have w : Wit x V W := ⟨nd,len,high⟩
  by_cases hi : i ∈ W
  · exact w.carry hi ij joint best rest
  apply (w.mono (y := y) ?_).above
  intro k hk
  by_cases kj : k = j
  · rw [kj]; exact gain
  exact rest k (fun e => hi (e ▸ hk)) kj

theorem Wit.lost (w : Wit x V W) (ij : i ≠ j)
    (loss : x i = y i + 1) (gain : y j = x j + 1)
    (rest : ∀ k, k ≠ i → k ≠ j → x k ≤ y k) (bad : ¬AboveN y 3 V) :
    i ∈ W ∧ j ∉ W ∧ ↑(W.map x).sum = V+1 := by
  have hi : i ∈ W := by
    apply Classical.byContradiction
    intro miss
    apply bad
    apply (w.mono (y := y) ?_).above
    intro k hk
    by_cases kj : k = j
    · subst k; omega
    exact rest k (fun e => miss (e ▸ hk)) kj
  obtain ⟨a,b,ia,ib,ab,ha,hb,sum⟩ := w.split hi
  have hv := w.high
  have aj : a ≠ j := by
    intro e; subst a
    have := rest b ib.symm ab.symm
    exact bad (triple ia ib ab (by omega))
  have bj : b ≠ j := by
    intro e; subst b
    have := rest a ia.symm ab
    exact bad (triple ia ib ab (by omega))
  have hj : j ∉ W := by
    intro mem
    have len := List.Nodup.length_le_of_subset (l₁ := [i,a,b,j]) (l₂ := W)
      (by simp [ia,ib,ij,ab,aj,bj]) (by simp [hi,ha,hb,mem])
    simp [w.len] at len
  have := rest a ia.symm aj
  have := rest b ib.symm bj
  refine ⟨hi,hj,?_⟩
  apply Classical.byContradiction
  intro neq
  exact bad (triple ia ib ab (by omega))

#print axioms Wit.lost
