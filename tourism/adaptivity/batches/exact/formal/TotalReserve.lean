import TotalBase

/-!
# Reserving two positions for an adaptive lower bound

Reserve the last query independently in two disjoint sets. The path
constructed by the induction is the path of an actual passing input.
With a residual unit, leaving the passing set unfinished forces every
position in a contrasting set to have been read.
-/
namespace Transfers.ExactTotal

variable {m a b : Nat} {E F K Q : List (Fin m)} {i j : Fin m}
  {x y : Row m} {g : Game m} {t : Tree m}

def Last (E Q : List (Fin m)) (i : Fin m) := i ∈ E ∧ (i ∈ Q → E ⊆ Q)

private theorem advance (r : Last E Q i) (l : Fin m) :
    ∃ j, Last E (Q ++ [l]) j ∧ (i = j ∨ (i ∉ Q ∧ j ∉ Q)) := by
  by_cases h : ∃ j ∈ E, j ∉ Q ++ [l]
  · obtain ⟨j,hj,hole⟩ := h
    have miss : j ∉ Q := fun z => hole (List.mem_append.mpr (.inl z))
    exact ⟨j,⟨hj,fun h => False.elim (hole h)⟩,.inr ⟨fun h => miss (r.2 h hj),miss⟩⟩
  exact ⟨i,⟨r.1,fun _ {_} he => Decidable.byContradiction fun no => h ⟨_,he,no⟩⟩,.inl rfl⟩

theorem play (t : Tree m) (a b : Nat) (u : Last E Q i) (v : Last F Q j) :
    ∃ p q, Last E (Q ++ t.path (pair p a q b)) p ∧ Last F (Q ++ t.path (pair p a q b)) q ∧
      Agree Q (pair i a j b) (pair p a q b) := by
  induction t generalizing Q i j with
  | leaf => exact ⟨i,j,by simpa [Tree.path] using u,by simpa [Tree.path] using v,fun _ _ => rfl⟩
  | ask l next ih =>
    obtain ⟨p,hp,sp⟩ := advance u l
    obtain ⟨q,hq,sq⟩ := advance v l
    have step : Agree Q (pair i a j b) (pair p a q b) := by
      intro z hz
      have ep : (z = i) = (z = p) := by
        rcases sp with e | ⟨left,right⟩
        · rw [e]
        exact propext ⟨fun h => False.elim (left (h ▸ hz)),fun h => False.elim (right (h ▸ hz))⟩
      have eq : (z = j) = (z = q) := by
        rcases sq with e | ⟨left,right⟩
        · rw [e]
        exact propext ⟨fun h => False.elim (left (h ▸ hz)),fun h => False.elim (right (h ▸ hz))⟩
      simp only [pair,ep,eq]
    obtain ⟨p',q',lp,lq,same⟩ := ih (pair p a q b l) hp hq
    have e := same l (by simp)
    refine ⟨p',q',?_,?_,fun z hz => (step z hz).trans (same z (List.mem_append.mpr (.inl hz)))⟩
    · rw [Tree.path,← e]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using lp
    rw [Tree.path,← e]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using lq

theorem last_pair (t : Tree m) (a b : Nat) (he : ∃ i, i ∈ E) (hf : ∃ j, j ∈ F) :
    ∃ i j, Last E (t.path (pair i a j b)) i ∧ Last F (t.path (pair i a j b)) j := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hf
  obtain ⟨p,q,u,v,_⟩ := play (E := E) (F := F) (Q := []) (i := i) (j := j)
    t a b ⟨hi,by simp⟩ ⟨hj,by simp⟩
  exact ⟨p,q,u,v⟩

theorem same_eval (same : Agree (t.path x) x y) : t.eval x = t.eval y := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval,Tree.eval,← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem i hk))

theorem disjoint_length (ne : E.Nodup) (nf : F.Nodup) (dis : ∀ i ∈ E, i ∉ F)
    (se : E ⊆ Q) (sf : F ⊆ Q) : E.length + F.length ≤ Q.length := by
  have nd : (E ++ F).Nodup :=
    List.nodup_append.mpr ⟨ne,nf,fun i hi _ hj eq => dis i hi (eq.symm ▸ hj)⟩
  rw [← List.length_append]
  exact nd.length_le_of_subset (fun _ h => (List.mem_append.mp h).elim (fun e => se e) (fun f => sf f))

namespace Game

structure Run (g : Game m) (t : Tree m) : Prop where
  solves : t.Solves g.c g.R g.vote
  within : t.Within g.c g.R g.D

theorem run (g : Game m) : ∃ t, g.Run t := by
  obtain ⟨t,a,b⟩ := g.ok
  exact ⟨t,a,b⟩

theorem Run.replay (r : g.Run t) (pass : g.Good x) (ok : g.OK y)
    (same : Agree (t.path x) x y) : g.Yes y := by
  change g.vote y = true
  rw [← r.solves y ok,← same_eval same,r.solves x pass.ok]
  exact pass.yes

/-- Moving a unit to an unqueried zero creates a third positive entry. -/
theorem Run.required (r : g.Run t) (h : g.Good x) (ne : i ≠ j)
    (hi : 2 ≤ x i) (hj : 0 < x j) : i ∈ t.path x := by
  apply Decidable.byContradiction
  intro miss
  obtain ⟨l,_,hole⟩ := untouched (Q := i :: j :: t.path x) (List.nodup_finRange m) (by
    simp only [List.length_cons,List.length_finRange]
    have := g.short
    have := r.within _ h.ok
    omega)
  simp only [List.mem_cons,not_or] at hole
  have full := h.two ne (by omega) hj
  have zero : x l = 0 := by
    have e := congrFun (unique_pair (x := x) ne (by have := h.ok.2; omega)) l
    rwa [off hole.1 hole.2.1] at e
  obtain ⟨z,ok,tr⟩ := Batch.move_unit h.ok (Ne.symm hole.1) (by omega)
    (by rw [zero]; exact g.pos l)
  have pass : g.Good z := ⟨ok,r.replay h ok (Batch.transfer_agree tr miss hole.2.2)⟩
  have := tr.loss
  have := tr.off j ne.symm (Ne.symm hole.2.1)
  have := pass.two ne (by omega) (by omega)
  omega

theorem rectangle (ne : E.Nodup) (nf : F.Nodup) (dis : ∀ i ∈ E, i ∉ F)
    (he : ∃ i, i ∈ E) (hf : ∃ j, j ∈ F) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (good : ∀ i ∈ E, ∀ j ∈ F, g.Good (pair i a j b)) : E.length + F.length ≤ g.D := by
  obtain ⟨t,r⟩ := g.run
  obtain ⟨i,j,u,v⟩ := last_pair t a b he hf
  have ij : i ≠ j := fun eq => dis i u.1 (eq.symm ▸ v.1)
  have h := good i u.1 j v.1
  have e := u.2 (r.required h ij (by rw [left]; omega) (by rw [right ij]; omega))
  have f := v.2 (r.required h ij.symm (by rw [right ij]; omega) (by rw [left]; omega))
  exact Nat.le_trans (disjoint_length ne nf dis e f) (r.within _ h.ok)

theorem star (nf : F.Nodup) (miss : i ∉ F) (hf : ∃ j, j ∈ F)
    (ha : 0 < a) (hb : 2 ≤ b) (good : ∀ j ∈ F, g.Good (pair i a j b)) :
    F.length + (if 2 ≤ a then 1 else 0) ≤ g.D := by
  by_cases big : 2 ≤ a
  · have h := rectangle (E := [i]) (by simp) nf (by simpa using miss)
      ⟨i,by simp⟩ hf big hb (by simpa using good)
    rw [List.length_cons,List.length_nil] at h
    rw [ite_eq_left big]
    omega
  obtain ⟨t,r⟩ := g.run
  obtain ⟨p,j,u,v⟩ := last_pair (E := [i]) t a b ⟨i,by simp⟩ hf
  obtain rfl : p = i := List.mem_singleton.mp u.1
  have ne : p ≠ j := fun eq => miss (eq.symm ▸ v.1)
  have h := good j v.1
  have f := v.2 (r.required h ne.symm (by rw [right ne]; omega) (by rw [left]; omega))
  have := nf.length_le_of_subset f
  have := r.within _ h.ok
  rw [ite_eq_right big]
  omega

theorem residual (ne : E.Nodup) (nf : F.Nodup) (nk : K.Nodup)
    (ef : ∀ i ∈ E, i ∉ F) (ek : ∀ i ∈ E, i ∉ K)
    (he : ∃ i, i ∈ E) (hf : ∃ j, j ∈ F) (ha : 2 ≤ a)
    (good : ∀ i ∈ E, ∀ j ∈ F, g.Good (pair i a j 1))
    (bad : ∀ i ∈ E, ∀ j ∈ K, ¬g.Yes (pair i a j 1)) :
    E.length + min F.length K.length ≤ g.D := by
  obtain ⟨t,r⟩ := g.run
  obtain ⟨i,j,u,v⟩ := last_pair t a 1 he hf
  have ij : i ≠ j := fun eq => ef i u.1 (eq.symm ▸ v.1)
  have h := good i u.1 j v.1
  have e := u.2 (r.required h ij (by rw [left]; omega) (by rw [right ij]; decide))
  have len := r.within _ h.ok
  by_cases asked : j ∈ t.path (pair i a j 1)
  · have := disjoint_length ne nf ef e (v.2 asked)
    omega
  have all : K ⊆ t.path (pair i a j 1) := by
    intro l hl
    apply Decidable.byContradiction
    intro miss
    have il : i ≠ l := fun eq => ek i u.1 (eq.symm ▸ hl)
    have eq := h.ok.2
    rw [pair_sum ij] at eq
    apply bad i u.1 l hl
    apply r.replay h (pair_ok il eq (by simpa using h.ok.1 i) (g.pos l))
    intro z hz
    have zj : z ≠ j := fun e => asked (e ▸ hz)
    have zl : z ≠ l := fun e => miss (e ▸ hz)
    simp [pair,zj,zl]
  have := disjoint_length ne nk ek e all
  omega

#print axioms Run.required
#print axioms rectangle
#print axioms star
#print axioms residual

end Game
end Transfers.ExactTotal
