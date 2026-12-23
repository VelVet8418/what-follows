import SevenReserve

/-!
# Forced queries on three-positive passes in seven columns

Every heavy entry is read. If all three entries are heavy, then the
path queries exactly those three positions. Two such inputs agreeing
on the common positions coincide.
-/
namespace Transfers.SevenTight

variable {R : Nat} {c x y : Row 7} {V : Int} {t : Tree 7}
variable {W U : List (Fin 7)} {i : Fin 7}

noncomputable def label (c : Row 7) (R : Nat) (V : Int) :=
  voteN c 3 3 (↑R - 1) (V - 1)

structure Pass (c : Row 7) (R : Nat) (V : Int) (x : Row 7)
    (W : List (Fin 7)) : Prop where
  feasible : Feasible c R x
  yes : label c R V x = true
  nd : W.Nodup
  len : W.length = 3
  on : ∀ l ∈ W, 0 < x l
  off : ∀ l, l ∉ W → x l = 0

structure Shallow (c : Row 7) (R : Nat) (V : Int) (t : Tree 7) : Prop where
  pos : ∀ l, 0 < c l
  solves : t.Solves c R (label c R V)
  budget : ∀ x, Feasible c R x → (t.path x).length ≤ 3

theorem Shallow.forced (g : Shallow c R V t) (p : Pass c R V x W)
    (hi : i ∈ W) (heavy : 2 ≤ x i) : i ∈ t.path x := by
  have bound := g.budget x p.feasible
  obtain ⟨q,_,miss⟩ := untouched (Q := W ++ t.path x) (List.nodup_finRange 7) (by
    rw [List.length_append,p.len,List.length_finRange]; omega)
  rw [List.mem_append,not_or] at miss
  have zero := p.off q miss.1
  have ne : i ≠ q := fun e => miss.1 (e ▸ hi)
  apply Decidable.byContradiction
  intro hidden
  obtain ⟨z,hz,tr⟩ := Batch.move_unit p.feasible ne (by omega) (by
    have := g.pos q; omega : x q < c q)
  have out := ThirdPosition.unchanged (Batch.transfer_agree tr hidden miss.2)
  rw [g.solves x p.feasible,g.solves z hz,p.yes] at out
  obtain ⟨⟨L,nl,ll,full⟩,_⟩ := voteN_true.mp out.symm
  have sub : q :: W ⊆ L := by
    intro e he
    apply Decidable.byContradiction
    intro outside
    have small := Gap.outside_zero nl (by have := hz.2; omega : total z ≤ (L.map z).sum) outside
    rcases List.mem_cons.mp he with rfl | mem
    · have := tr.gain; omega
    by_cases eq : e = i
    · subst e; have := tr.loss; omega
    have eq' : e ≠ q := fun h => miss.1 (h ▸ mem)
    have := tr.off e eq eq'
    have := p.on e mem
    omega
  have := (List.nodup_cons.mpr ⟨miss.1,p.nd⟩).length_le_of_subset sub
  rw [List.length_cons,p.len,ll] at this
  omega

theorem Shallow.exact_path (g : Shallow c R V t) (p : Pass c R V x W)
    (big : ∀ l ∈ W, 2 ≤ x l) (i : Fin 7) : i ∈ t.path x ↔ i ∈ W := by
  have sub : W ⊆ t.path x := fun l hl => g.forced p hl (big l hl)
  refine ⟨fun h => ?_,fun h => sub h⟩
  apply Decidable.byContradiction
  intro away
  have extra := (List.nodup_cons.mpr ⟨away,p.nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨h,sub⟩)
  rw [List.length_cons,p.len] at extra
  have := g.budget x p.feasible
  omega

private theorem common (t : Tree 7)
    (same : ∀ i ∈ t.path x, i ∈ t.path y → x i = y i) :
    t.path x = t.path y := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    rw [Tree.path,Tree.path] at same ⊢
    have eq := same i List.mem_cons_self List.mem_cons_self
    rw [eq] at same ⊢
    exact congrArg (List.cons i) (ih _ (fun l hx hy =>
      same l (List.mem_cons_of_mem i hx) (List.mem_cons_of_mem i hy)))

theorem Shallow.intersection (g : Shallow c R V t)
    (p : Pass c R V x W) (q : Pass c R V y U)
    (bx : ∀ l ∈ W, 2 ≤ x l) (by' : ∀ l ∈ U, 2 ≤ y l)
    (same : ∀ i ∈ W, i ∈ U → x i = y i) : x = y := by
  have eq := common (x := x) (y := y) t fun i hx hy =>
    same i ((g.exact_path p bx i).mp hx) ((g.exact_path q by' i).mp hy)
  funext i
  have member : i ∈ W ↔ i ∈ U := by
    rw [← g.exact_path p bx,← g.exact_path q by',eq]
  by_cases h : i ∈ W
  · exact same i h (member.mp h)
  rw [p.off i h,q.off i (fun hu => h (member.mpr hu))]

#print axioms Shallow.forced
#print axioms Shallow.intersection

end Transfers.SevenTight
