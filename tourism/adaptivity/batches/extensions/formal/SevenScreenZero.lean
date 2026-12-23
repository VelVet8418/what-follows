import SevenScreen
namespace Transfers.DisjointSupport.Problem
variable {s : Problem 7} {I J E A B : SList} {i j : SCol}

theorem zero_last (many : s.Many 5) (screen : Screen s.family s.big I [] 2)
    (len : I.length ≤ 2) : One s I [] := by
  cases screen with
  | stop stop => exact one_end stop
  | @first _ j _ out zero pos =>
    have unique : One s (j :: I) [] := by
      cases zero with
      | stop stop => exact one_end stop
      | @first _ k _ absent branch live =>
        cases live with
        | stop stop =>
          cases branch with
          | stop last =>
            obtain ⟨F,one⟩ := one_end last
            refine ⟨F,?_⟩
            intro E ok fit
            by_cases hit : k ∈ E
            · exact False.elim (end_impossible stop (by simp; omega) List.mem_cons_self ok
                (extend_positive fit hit absent))
            exact one E ok (extend_empty fit hit (by simp))
    obtain ⟨F,one⟩ := unique
    refine ⟨F,?_⟩
    intro E ok fit
    by_cases hit : j ∈ E
    · exact False.elim (positive_dead many pos (by simp; omega) List.mem_cons_self ok
        (extend_positive fit hit out))
    exact one E ok (extend_empty fit hit (by simp))

def Two (s : Problem 7) (I J : SList) :=
  ∃ A B, ∀ E, s.family E → Matches I J E → Shape E A ∨ Shape E B

theorem zero_two (many : s.Many 5) (screen : Screen s.family s.big I [] 3)
    (len : I.length ≤ 1) : Two s I [] := by
  cases screen with
  | stop stop =>
    obtain ⟨A,h⟩ := one_end stop
    exact ⟨A,A,fun E ok fit => .inl (h E ok fit)⟩
  | @first _ j _ out zero pos =>
    obtain ⟨A,first⟩ := zero_last many zero (by simp; omega)
    obtain ⟨B,second⟩ := positive_unique many pos (by simp; omega) List.mem_cons_self
    refine ⟨A,B,?_⟩
    intro E ok fit
    by_cases hit : j ∈ E
    · exact .inr (second E ok (extend_positive fit hit out))
    exact .inl (first E ok (extend_empty fit hit (by simp)))

def hidden (i j : SCol) := ((List.finRange 7).erase i).erase j

theorem hidden_spec (ne : i ≠ j) :
    (hidden i j).Nodup ∧ (hidden i j).length = 5 ∧
      ∀ k, k ∈ hidden i j ↔ k ≠ i ∧ k ≠ j := by
  have nd := List.nodup_finRange 7
  have h := nd.mem_erase_iff.mpr (And.intro ne.symm (List.mem_finRange _))
  refine ⟨(nd.erase i).erase j,?_,?_⟩
  · unfold hidden
    rw [List.length_erase_of_mem h,List.length_erase_of_mem (List.mem_finRange i),
      List.length_finRange]
  intro k
  unfold hidden
  rw [(nd.erase i).mem_erase_iff,nd.mem_erase_iff]
  simp [and_comm]

theorem twins (A B : SList) (ne : i ≠ j) :
    ∃ a ∈ hidden i j, ∃ b ∈ hidden i j, a ≠ b ∧
      (a ∈ A ↔ b ∈ A) ∧ (a ∈ B ↔ b ∈ B) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨nd,len,_⟩ := hidden_spec ne
  let f := fun k : SCol => (decide (k ∈ A),decide (k ∈ B))
  have aux (L : SList) (n : L.Nodup) (sub : L ⊆ hidden i j) : (L.map f).Nodup := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨miss,rest⟩ := List.nodup_cons.mp n
      refine List.nodup_cons.mpr ⟨?_,ih rest (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      intro hit
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp hit
      have ha := sub (List.mem_cons_self (a:=a))
      have hb' := sub (List.mem_cons_of_mem _ hb)
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      simp only [f] at e1 e2
      exact bad ⟨a,ha,b,hb',fun e => miss (e ▸ hb),
        by simpa using (show decide (a ∈ A) = true ↔ decide (b ∈ A) = true by rw [e1]),
        by simpa using (show decide (a ∈ B) = true ↔ decide (b ∈ B) = true by rw [e2])⟩
  have small : ((hidden i j).map f).length ≤ 4 :=
    (aux _ nd (fun _ h => h)).length_le_of_subset
      (l₂:=[(false,false),(false,true),(true,false),(true,true)]) (by
        intro p _
        obtain ⟨a,b⟩ := p; cases a <;> cases b <;> decide)
  rw [List.length_map,len] at small
  omega

#print axioms zero_two
#print axioms twins
end Transfers.DisjointSupport.Problem
