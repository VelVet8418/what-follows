import SevenScreenZero
namespace Transfers.DisjointSupport.Problem
variable {s : Problem 7} {I J E A B : SList} {i j a b : SCol}

theorem two_uniform (ne : i ≠ j) (two : Two s [j,i] J) :
    ∃ Q : SList, Q.length ≤ 3 ∧ ∀ E, s.family E → Matches [j,i] J E →
      UniformOn ([j,i] ++ Q) E := by
  obtain ⟨A,B,all⟩ := two
  obtain ⟨a,ha,b,hb,ab,p,q⟩ := twins A B ne
  obtain ⟨nd,len,mem⟩ := hidden_spec ne
  let Q := ((hidden i j).erase a).erase b
  have h := nd.mem_erase_iff.mpr (And.intro ab.symm hb)
  have outside (l) (out : l ∉ [j,i] ++ Q) : l = a ∨ l = b := by
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at out
    by_cases eq : l = a
    · exact .inl eq
    right
    apply Decidable.byContradiction
    intro lb
    exact out.2 ((nd.erase a).mem_erase_iff.mpr
      ⟨lb,nd.mem_erase_iff.mpr ⟨eq,(mem l).mpr ⟨out.1.2,out.1.1⟩⟩⟩)
  refine ⟨Q,?_,?_⟩
  · unfold Q
    rw [List.length_erase_of_mem h,List.length_erase_of_mem ha,len]; decide
  intro E ok fit
  have same : a ∈ E ↔ b ∈ E := by
    rcases all E ok fit with m|m
    · exact (m a).trans (p.trans (m b).symm)
    exact (m a).trans (q.trans (m b).symm)
  by_cases yes : a ∈ E
  · left
    intro l out
    rcases outside l out with rfl|rfl
    · exact yes
    exact same.mp yes
  right
  intro l out
  rcases outside l out with rfl|rfl
  · exact yes
  exact fun hit => yes (same.mpr hit)

theorem swap_family (ok : s.family [i,j,a]) : s.family [j,i,a] := by
  have nd := ok.nd
  simp at nd
  exact reorder ok (by simp [Ne.symm nd.1.1,nd.2,nd.1.2]) rfl (by simp)

theorem flip_pair (rule : PairPlan s.family s.big I i j 2) :
    PairPlan s.family s.big I j i 2 := by
  obtain ⟨H,h,heavy⟩ := rule.heavy
  obtain ⟨L,l,light⟩ := rule.light
  exact ⟨⟨H,h,fun x out ok => heavy x out (swap_family ok)⟩,
    ⟨L,l,fun x y a b ok => swap_family (light x y a b (swap_family ok))⟩⟩

theorem raise_pair (rule : PairPlan s.family s.big I i j 2) :
    PairPlan s.family s.big I i j 3 := by
  obtain ⟨H,h,heavy⟩ := rule.heavy
  obtain ⟨L,l,light⟩ := rule.light
  exact ⟨⟨H,by omega,heavy⟩,⟨L,by omega,light⟩⟩

theorem first_choice (many : s.Many 5) (screen : Screen s.family s.big [i] [i] 3) :
    ∃ j, i ≠ j ∧ One s [j,i] [i] ∧ PairPlan s.family s.big [j,i] i j 2 := by
  cases screen with
  | stop stop =>
    obtain ⟨j,_,out⟩ := untouched (Q:=[i]) (List.nodup_finRange 7) (by simp)
    have ij : i ≠ j := fun e => out (by simp [e])
    have no (E) (ok : s.family E) (hit : i ∈ E) : False :=
      end_impossible stop (by simp) (by simp) ok (by
        intro a ha; obtain rfl := List.mem_singleton.mp ha; simp [hit])
    refine ⟨j,ij,one_empty (fun E ok fit => no E ok ((fit i (by simp)).mpr (by simp))),
      ⟨[],by simp,?_⟩,⟨[],by simp,?_⟩⟩
    · intro a _ ok
      exact False.elim (no _ ok (by simp))
    intro a b _ _ ok
    exact False.elim (no _ ok (by simp))
  | @second _ _ j _ out next pair =>
    exact ⟨j,fun e => out (by simp [e]),positive_unique many next (by simp) (by simp),pair⟩

theorem two_lists (many : s.Many 5) (zero : Screen s.family s.big [i] [] 3)
    (pos : Screen s.family s.big [i] [i] 3) : Plan s.family s.big 5 := by
  obtain ⟨j,ne,one,pair⟩ := first_choice many pos
  refine ⟨[j,i],by simp,?_,?_⟩
  · intro J _ few
    apply two_uniform ne
    by_cases hit : i ∈ J
    · obtain ⟨A,h⟩ := one
      refine ⟨A,A,?_⟩
      intro E ok fit
      obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp
        (by have := List.length_pos_of_mem hit; omega : J.length = 1)
      rw [eq] at hit fit
      obtain rfl := List.mem_singleton.mp hit
      exact .inl (h E ok fit)
    obtain ⟨A,B,h⟩ := zero_two many zero (by simp)
    refine ⟨A,B,?_⟩
    intro E ok fit
    apply h E ok
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    rw [fit a (by simp)]; simp [hit]
  intro a ha b hb ab
  simp at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact False.elim (ab rfl)
  · exact raise_pair (flip_pair pair)
  · exact raise_pair pair
  exact False.elim (ab rfl)

theorem screen_seven (many : s.Many 5) (screen : Screen s.family s.big [] [] 4) :
    Plan s.family s.big 5 := by
  cases screen with
  | first _ zero pos => exact two_lists many zero pos
  | stop stop =>
    have no (E) (ok : s.family E) : False := by
      have sub : List.finRange 7 ⊆ E := fun a _ => stop E ok (by simp [Matches]) a (by simp)
      have := (List.nodup_finRange 7).length_le_of_subset sub
      rw [List.length_finRange,ok.len] at this
      omega
    exact ⟨[],by simp,fun _ _ _ => ⟨[],by simp,fun E ok _ => False.elim (no E ok)⟩,
      fun _ h => False.elim (List.not_mem_nil h)⟩

theorem seven_four (tree : AdaptiveAtMost s.c s.R s.vote 4) :
    TwoBatchAtMost s.c s.R s.vote 5 := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨_,_,many,screen,no⟩ := obstruction tree loss
  exact no (screen_seven many screen)

#print axioms screen_seven
#print axioms seven_four
end Transfers.DisjointSupport.Problem
