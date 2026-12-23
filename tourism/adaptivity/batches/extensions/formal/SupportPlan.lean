import SupportGame

/-!
# Constructing a valid two-list strategy from the support test

A passing completion is used only to verify a proposed continuation.
The choice of that continuation depends on the first replies alone.
-/
namespace Transfers.DisjointSupport.Problem

variable {m d : Nat} {s : Problem m} {x y z : Row m}
variable {I Q E : List (Fin m)} {i j l : Fin m}

theorem one_left (hz : s.OK z) (ne : i ≠ j) (sum : z i + z j + 1 = s.R) :
    ∃ a, a ≠ i ∧ a ≠ j ∧ 0 < z a ∧ ∀ b, b ∉ [i,j,a] → z b = 0 := by
  have some : ∃ a, a ≠ i ∧ a ≠ j ∧ 0 < z a := by
    apply Classical.byContradiction
    intro no
    have eq := Batch.total_supported (x := z) (E := [i,j]) (by simp [ne]) (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
      exact Nat.eq_zero_of_not_pos fun pos => no ⟨a,ha.1,ha.2,pos⟩)
    simp at eq
    have := hz.2
    omega
  obtain ⟨a,ai,aj,pos⟩ := some
  have nd : [i,j,a].Nodup := by simp [ne,Ne.symm ai,Ne.symm aj]
  exact ⟨a,ai,aj,pos,fun _ miss => Gap.outside_zero nd (by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := hz.2
    omega) miss⟩

theorem light (ok : s.family [i,j,l]) (off : ∀ a, a ∉ [i,j,l] → x a = 0)
    (hi : i ∈ Q) (hj : j ∈ Q) (sum : x i + x j + 1 = s.R)
    (all : ∀ a, a ∉ Q → s.family [i,j,a]) : s.Cert x Q := by
  intro z hz agree
  obtain ⟨ij,il,jl⟩ : i ≠ j ∧ i ≠ l ∧ j ≠ l := by simpa [and_assoc] using ok.nd
  obtain ⟨a,ai,aj,pa,zero⟩ := one_left hz ij (by rw [← agree i hi,← agree j hj]; exact sum)
  by_cases aq : a ∈ Q
  · have eq : a = l := by
      apply Decidable.byContradiction
      intro ne
      have := off a (by simp [ai,aj,ne])
      rw [← agree a aq] at pa
      omega
    subst a
    exact ok.yes hz zero
  exact (all a aq).yes hz zero

theorem pair_enough (rule : PairPlan s.family s.big I i j d) (ne : i ≠ j)
    (hi : i ∈ I) (hj : j ∈ I) (pi : 0 < x i) (pj : 0 < x j) :
    ∃ Q : List (Fin m), Q.length ≤ d ∧
      ∀ y, s.OK y → s.Yes y → Agree I y x → s.Cert y (I ++ Q) := by
  have support (y) (hy : s.OK y) (yes : s.Yes y) (agree : Agree I y x) :
      ∃ l, s.family [i,j,l] ∧ (∀ a, a ∉ [i,j,l] → y a = 0) ∧
        0 < y l ∧ x i + x j + y l = s.R := by
    obtain ⟨E,ok,mem⟩ := passing hy yes
    have ei := (mem i).mpr (by rw [agree i hi]; exact pi)
    have ej := (mem j).mpr (by rw [agree j hj]; exact pj)
    obtain ⟨l,cand,eq⟩ := third ok ei ej ne
    have off (a) (miss : a ∉ [i,j,l]) : y a = 0 :=
      Nat.eq_zero_of_not_pos fun p => miss ((eq a).mp ((mem a).mpr p))
    have sum := hy.2
    rw [Batch.total_supported cand.nd off] at sum
    refine ⟨l,cand,off,cand.positive s.sep hy off (by simp),?_⟩
    simpa [agree i hi,agree j hj,Nat.add_assoc] using sum
  have finish {y : Row m} {l : Fin m} (Q : List (Fin m)) (hy : s.OK y) (ok : s.family [i,j,l])
      (off : ∀ a, a ∉ [i,j,l] → y a = 0) (hl : l ∈ I ++ Q) : s.Cert y (I ++ Q) := by
    apply uniform ok hy off
    right
    intro a ha mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ha (List.mem_append.mpr (.inl hi))
    · exact ha (List.mem_append.mpr (.inl hj))
    exact ha hl
  by_cases unit : x i + x j + 1 = s.R
  · obtain ⟨Q,len,all⟩ := rule.light
    refine ⟨Q,len,?_⟩
    intro y hy yes agree
    obtain ⟨l,ok,off,_,_⟩ := support y hy yes agree
    by_cases hl : l ∈ I ++ Q
    · exact finish Q hy ok off hl
    exact light ok off (List.mem_append.mpr (.inl hi)) (List.mem_append.mpr (.inl hj))
      (by rw [agree i hi,agree j hj]; exact unit) (fun a ha => all l a hl ha ok)
  obtain ⟨Q,len,all⟩ := rule.heavy
  refine ⟨Q,len,?_⟩
  intro y hy yes agree
  obtain ⟨l,ok,off,pos,sum⟩ := support y hy yes agree
  have large : s.big l := by unfold big; have := hy.1 l; omega
  exact finish Q hy ok off (Decidable.byContradiction fun miss => all l miss ok large)

theorem continuation (I : List (Fin m))
    (few : ∀ J : List (Fin m), J ⊆ I → J.length ≤ 1 →
      ∃ Q : List (Fin m), Q.length ≤ d ∧
        ∀ E, s.family E → Matches I J E → UniformOn (I ++ Q) E)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PairPlan s.family s.big I i j d)
    (x : Row m) :
    ∃ Q : List (Fin m), Q.length ≤ d ∧
      ∀ y, s.OK y → s.Yes y → Agree I y x → s.Cert y (I ++ Q) := by
  let J := (List.finRange m).filter fun i => decide (i ∈ I ∧ 0 < x i)
  have mem (i) : i ∈ J ↔ i ∈ I ∧ 0 < x i := by simp [J]
  have sub : J ⊆ I := fun _ h => ((mem _).mp h).1
  by_cases small : J.length ≤ 1
  · obtain ⟨Q,len,rule⟩ := few J sub small
    refine ⟨Q,len,?_⟩
    intro y hy yes same
    obtain ⟨E,ok,pe⟩ := passing hy yes
    have matchE : Matches I J E := by
      intro i hi
      rw [pe,mem,same i hi,and_iff_right hi]
    exact uniform ok hy (fun a ha => Nat.eq_zero_of_not_pos (fun p => ha ((pe a).mpr p)))
      (rule E ok matchE)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil J (List.ne_nil_of_length_pos (by omega))
  obtain ⟨j,hj,ne⟩ := Gates.remaining hi (List.filter_sublist.nodup (List.nodup_finRange m))
    (by omega)
  exact pair_enough (pair i (sub hi) j (sub hj) ne.symm) ne.symm (sub hi) (sub hj)
    ((mem i).mp hi).2 ((mem j).mp hj).2

theorem batches (plan : Plan s.family s.big d) : TwoBatchAtMost s.c s.R s.vote d := by
  obtain ⟨I,fit,few,pair⟩ := plan
  apply two_batch_iff.mpr
  refine ⟨I,?_⟩
  intro x _
  obtain ⟨Q,len,work⟩ := continuation I few pair x
  refine ⟨Q,by omega,?_⟩
  intro y z hy hz ay az same
  have agree : Agree (I ++ Q) y z := by
    intro i hi
    rcases List.mem_append.mp hi with a | a
    · exact (ay i a).trans (az i a).symm
    exact same i a
  exact Bool.eq_iff_iff.mpr ⟨fun yes => work y hy yes ay z hz agree,
    fun yes => work z hz yes az y hy (fun i hi => (agree i hi).symm)⟩

#print axioms pair_enough
#print axioms continuation
#print axioms batches

end Transfers.DisjointSupport.Problem
