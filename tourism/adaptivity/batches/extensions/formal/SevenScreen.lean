import SupportBound
namespace Transfers.DisjointSupport.Problem
abbrev SCol := Fin 7
abbrev SList := List SCol
variable {s : Problem 7} {I J E : SList} {i j : SCol} {b : Nat}

def Shape (E F : SList) := ∀ a, a ∈ E ↔ a ∈ F
def One (s : Problem 7) (I J : SList) :=
  ∃ F, ∀ E, s.family E → Matches I J E → Shape E F

theorem one_empty (no : ∀ E, s.family E → Matches I J E → False) : One s I J :=
  ⟨[],fun E ok fit => False.elim (no E ok fit)⟩

theorem one_end (stop : Terminal s.family I []) : One s I [] := by
  refine ⟨(List.finRange 7).filter fun a => decide (a ∉ I),?_⟩
  intro E ok fit a
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact ⟨fun h hi => (List.not_mem_nil ((fit a hi).mp h)),stop E ok fit a⟩

theorem end_impossible (stop : Terminal s.family I [i]) (short : I.length ≤ 4) (hi : i ∈ I)
    (ok : s.family E) (fit : Matches I [i] E) : False := by
  have hit := (fit i hi).mpr (by simp)
  obtain ⟨a,_,miss⟩ := untouched (Q:=I.erase i ++ E) (List.nodup_finRange 7) (by
    rw [List.length_append,List.length_erase_of_mem hi,ok.len,List.length_finRange]
    omega)
  rw [List.mem_append,not_or] at miss
  have ne : a ≠ i := fun e => miss.2 (e ▸ hit)
  exact miss.2 (stop E ok fit a (fun h => miss.1 ((List.mem_erase_of_ne ne).mpr h)))

theorem light_covers (many : s.Many 5) (plan : PairPlan s.family s.big I i j b)
    (size : I.length + b + b ≤ 5) :
    ∃ Q : SList, Q.length ≤ b ∧ ∀ l, l ∉ I → s.family [i,j,l] → l ∈ Q := by
  obtain ⟨H,h,heavy⟩ := plan.heavy
  obtain ⟨L,l,light⟩ := plan.light
  obtain ⟨a,ha,big⟩ := many (I ++ H ++ L) (by simp only [List.length_append]; omega)
  simp only [List.mem_append,not_or] at ha
  refine ⟨L,l,?_⟩
  intro k out ok
  apply Decidable.byContradiction
  intro miss
  have other := light k a (by simp [out,miss]) (by simp [ha]) ok
  exact heavy a (by simp [ha]) other big

theorem third_into (ok : s.family E) (fit : Matches I [i] E) (hi : i ∈ I)
    (hj : j ∉ I) (hit : j ∈ E) :
    ∃ l, l ∉ j :: I ∧ s.family [i,j,l] ∧ Shape E [i,j,l] := by
  have mem := (fit i hi).mpr (by simp)
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  obtain ⟨l,cand,eq⟩ := third ok mem hit ij
  have clean : i ≠ l ∧ j ≠ l := by have h := cand.nd; simp at h; exact ⟨h.1.2,h.2⟩
  have hl := (eq l).mpr (by simp)
  refine ⟨l,?_,cand,eq⟩
  intro h
  rcases List.mem_cons.mp h with rfl|a
  · exact clean.2 rfl
  exact clean.1 (List.mem_singleton.mp ((fit l a).mp hl)).symm

theorem extend_empty (fit : Matches I J E) (miss : j ∉ E) (abs : j ∉ J) :
    Matches (j :: I) J E := by
  intro a h
  rcases List.mem_cons.mp h with rfl|h
  · simp [miss,abs]
  exact fit a h

theorem extend_positive (fit : Matches I [] E) (hit : j ∈ E) (out : j ∉ I) :
    Matches (j :: I) [j] E := by
  intro a h
  rcases List.mem_cons.mp h with rfl|h
  · simp [hit]
  have ne : a ≠ j := fun e => out (e ▸ h)
  rw [fit a h]; simp [ne]

theorem positive_dead (many : s.Many 5) (screen : Screen s.family s.big I [i] 1)
    (len : I.length ≤ 3) (hi : i ∈ I) (ok : s.family E) (fit : Matches I [i] E) : False := by
  cases screen with
  | stop stop => exact end_impossible stop (by omega) hi ok fit
  | @second _ _ j _ out next pair =>
    by_cases hit : j ∈ E
    · obtain ⟨l,miss,cand,_⟩ := third_into ok fit hi out hit
      obtain ⟨Q,small,cover⟩ := light_covers many pair (by simp; omega)
      have mem := cover l miss cand
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)] at mem
      exact List.not_mem_nil mem
    cases next with
    | stop end' =>
      have ne : j ≠ i := fun e => out (e ▸ hi)
      exact end_impossible end' (by simp; omega) (List.mem_cons_of_mem j hi) ok
        (extend_empty fit hit (by simp [ne]))

theorem positive_unique (many : s.Many 5) (screen : Screen s.family s.big I [i] 2)
    (len : I.length ≤ 2) (hi : i ∈ I) : One s I [i] := by
  cases screen with
  | stop stop => exact one_empty fun _ ok fit => end_impossible stop (by omega) hi ok fit
  | @second _ _ j _ out next pair =>
    obtain ⟨Q,small,cover⟩ := light_covers many pair (by simp; omega)
    refine ⟨i :: j :: Q,?_⟩
    intro E ok fit
    by_cases hit : j ∈ E
    · obtain ⟨l,miss,cand,eq⟩ := third_into ok fit hi out hit
      have mem := cover l miss cand
      have eqQ : Q = [l] := by
        obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp
          (by have := List.length_pos_of_mem mem; omega : Q.length=1)
        rw [ha] at mem
        rw [ha,List.mem_singleton.mp mem]
      rw [eqQ]
      exact eq
    have ne : j ≠ i := fun e => out (e ▸ hi)
    exact False.elim (positive_dead many next (by simp; omega) (List.mem_cons_of_mem j hi) ok
      (extend_empty fit hit (by simp [ne])))

#print axioms positive_unique
end Transfers.DisjointSupport.Problem
