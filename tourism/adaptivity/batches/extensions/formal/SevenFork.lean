import SevenMobile

/-!
# Mobile triples with either two or three heavy entries
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R : Nat} {c x : Row 7} {V : Int} {t : Tree 7}
variable {W : List (Fin 7)} {i q : Fin 7}

theorem Pass.force (p : Pass c R V x W) (pos : ∀ k, 0 < c k)
    (sol : t.Solves c R (label c R V)) (hi : i ∈ W) (heavy : 2 ≤ x i)
    (hole : q ∉ W) (away : q ∉ t.path x) : i ∈ t.path x := by
  have zero := p.off q hole
  have ne : i ≠ q := fun e => hole (e ▸ hi)
  apply Decidable.byContradiction
  intro hidden
  obtain ⟨z,hz,tr⟩ := Batch.move_unit p.feasible ne (by omega) (by
    have := pos q; omega : x q < c q)
  have out := ThirdPosition.unchanged (Batch.transfer_agree tr hidden away)
  rw [sol x p.feasible,sol z hz,p.yes] at out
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
    have eq' : e ≠ q := fun h => hole (h ▸ mem)
    have := tr.off e eq eq'
    have := p.on e mem
    omega
  have := (List.nodup_cons.mpr ⟨hole,p.nd⟩).length_le_of_subset sub
  rw [List.length_cons,p.len,ll] at this
  omega



def mobile : List (Fin 7) := [1,2,3]

theorem no_mobile_three (g : Shallow c R V t)
    (P : Fin 7 → Row 7) (base : Row 7)
    (same : ∀ i ∈ mobile, ∀ k, k ≠ i → P i k = base k)
    (rows : ∀ i ∈ mobile, Pass c R V (P i) [i,4,5] ∧ 2 ≤ P i i ∧ 2 ≤ P i 4) : False := by
  obtain ⟨i,hi,last⟩ := choose_last P base same t (E := mobile) ⟨1,by decide⟩
  obtain ⟨p,bi,b4⟩ := rows i hi
  have hit := g.forced p (by simp) bi
  have hit4 := g.forced p (by simp) b4
  have nd : ((4 : Fin 7) :: mobile).Nodup := by decide
  have le := nd.length_le_of_subset (List.cons_subset.mpr ⟨hit4,last.cover hit⟩)
  have := g.budget _ p.feasible
  change 4 ≤ _ at le
  omega

theorem no_mobile_four (pos : ∀ k, 0 < c k)
    (sol : t.Solves c R (label c R V)) (dep : t.Within c R 4)
    (P Q : Fin 7 → Row 7) (b e : Row 7)
    (sp : ∀ i ∈ mobile, ∀ k, k ≠ i → P i k = b k)
    (sq : ∀ i ∈ mobile, ∀ k, k ≠ i → Q i k = e k)
    (px : ∀ i ∈ mobile, Pass c R V (P i) [i,4,5] ∧
      2 ≤ P i i ∧ 2 ≤ P i 4 ∧ 2 ≤ P i 5)
    (qy : ∀ i ∈ mobile, Pass c R V (Q i) [i,4,6] ∧
      2 ≤ Q i i ∧ 2 ≤ Q i 4) : False := by
  obtain ⟨i,hi,li⟩ := choose_last P b sp t (E := mobile) ⟨1,by decide⟩
  obtain ⟨j,hj,lj⟩ := choose_last Q e sq t (E := mobile) ⟨1,by decide⟩
  obtain ⟨p,bi,b4,b5⟩ := px i hi
  obtain ⟨q,bj,c4⟩ := qy j hj
  have short := dep _ p.feasible
  have tiny := dep _ q.feasible
  have none (k) (hk : k ∈ [i,4,5]) : k ∉ t.path (P i) := by
    intro hit
    obtain ⟨a,hole,miss⟩ := zero_available p.len hk hit (by omega)
    have ha := p.force pos sol (by simp) bi hole miss
    have hb := p.force pos sol (by simp) b4 hole miss
    have hc := p.force pos sol (by simp) b5 hole miss
    have nd : ((4 : Fin 7) :: 5 :: mobile).Nodup := by decide
    have le := nd.length_le_of_subset
      (List.cons_subset.mpr ⟨hb,List.cons_subset.mpr ⟨hc,li.cover ha⟩⟩)
    change 5 ≤ _ at le
    omega
  have six : (6 : Fin 7) ∈ t.path (P i) := by
    have ne : (6 : Fin 7) ≠ i := fun h => (by decide : (6 : Fin 7) ∉ mobile) (h ▸ hi)
    exact Decidable.byContradiction fun miss =>
      none i (by simp) (p.force pos sol (by simp) bi (by simp [ne]) miss)
  have notsix : (6 : Fin 7) ∉ t.path (Q j) := by
    intro hit
    obtain ⟨a,hole,miss⟩ := zero_available q.len (by simp) hit (by omega)
    have ha := q.force pos sol (by simp) bj hole miss
    have hb := q.force pos sol (by simp) c4 hole miss
    have nd : ((4 : Fin 7) :: 6 :: mobile).Nodup := by decide
    have le := nd.length_le_of_subset
      (List.cons_subset.mpr ⟨hb,List.cons_subset.mpr ⟨hit,lj.cover ha⟩⟩)
    change 5 ≤ _ at le
    omega
  have eq := first_mobile (none i (by simp)) hi lj (by
    intro a ha hb aj
    have off : a ∉ [i,4,5] := fun h => none a h ha
    have a4 : a ≠ 4 := fun e => off (by simp [e])
    have a6 : a ≠ 6 := fun e => notsix (e ▸ hb)
    rw [p.off a off,q.off a (by simp [aj,a4,a6])])
  exact notsix (eq ▸ six)

#print axioms no_mobile_three
#print axioms no_mobile_four

end Transfers.SevenTight
