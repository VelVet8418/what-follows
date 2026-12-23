import SupportScreen
import SupportPlan

/-!
# The remaining finite implication

This file does not assume a bound on capacities or totals. The only
uncertified input to the conditional result is an implication about
finite sets of triples and columns. The companion programs test it
on a catalog containing the realizable rank-three families.
-/
namespace Transfers.DisjointSupport

variable {m h k d R : Nat} {c x y : Row m} {u v : Int}
variable {I : List (Fin m)} {i j : Fin m}

private theorem transport (f : Fin m → Fin m) (undo : ∀ a, f (f a) = a)
    (same : ∀ a, y (f a) = x a) : AboveN x h u → AboveN y h u := by
  rintro ⟨E,nd,len,mass⟩
  have inj (a b) (eq : f a = f b) : a = b := by rw [← undo a,← undo b,eq]
  have nd' : (E.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (fun {a b} ne eq => ne (inj a b eq))
  refine ⟨E.map f,nd',by rw [List.length_map,len],?_⟩
  rw [List.map_map,show y ∘ f = x by exact funext same]
  exact mass

/-- A transfer between two unit columns permutes their replies. -/
theorem hide_units (small : ∀ i, i ∉ I → c i = 1) :
    Sufficient c R (voteN c h k u v) I := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨x,y,hx,hy,tr,flip⟩
  by_cases hi : i ∈ I
  · exact .inl hi
  by_cases hj : j ∈ I
  · exact .inr hj
  have ci := small i hi
  have cj := small j hj
  have ij := tr.distinct
  have loss := tr.loss
  have gain := tr.gain
  have xi := hx.1 i
  have yj := hy.1 j
  let f (a : Fin m) := if a = i then j else if a = j then i else a
  have undo (a) : f (f a) = a := by
    by_cases ai : a = i
    · simp [ai,f,Ne.symm ij]
    by_cases aj : a = j
    · simp [aj,f,Ne.symm ij]
    simp [f,ai,aj]
  have same (a) : y (f a) = x a ∧ c (f a) = c a := by
    by_cases ai : a = i
    · rw [ai,show f i = j by simp [f]]; omega
    by_cases aj : a = j
    · rw [aj,show f j = i by simp [f,Ne.symm ij]]; omega
    rw [show f a = a by simp [f,ai,aj]]
    exact ⟨(tr.off a ai aj).symm,rfl⟩
  have both (a) : other c y (f a) = other c x a := by
    simp only [other,(same a).1,(same a).2]
  apply False.elim
  apply flip
  rw [Bool.eq_iff_iff,voteN_true,voteN_true,PassN,PassN]
  exact and_congr ⟨transport f undo (fun a => (same a).1),
    transport f undo (fun a => by rw [← (same (f a)).1,undo])⟩
    ⟨transport f undo both,transport f undo (fun a => by rw [← both (f a),undo])⟩

namespace Problem
variable {s : Problem m}

/-- A two-question loss requires these two conflicting finite conditions.
Many (d+1) means that even d+1 columns cannot include every nonunit. -/
theorem obstruction (tree : AdaptiveAtMost s.c s.R s.vote d)
    (hard : ¬ TwoBatchAtMost s.c s.R s.vote (d+1)) :
    3 ≤ d ∧ d+3 ≤ m ∧ s.Many (d+1) ∧
    Screen s.family s.big [] [] d ∧ ¬ Plan s.family s.big (d+1) := by
  have deep : 3 ≤ d := Nat.le_of_not_gt fun lt =>
    hard ((depth_two tree (by omega)).mono (by omega))
  have room : d+3 ≤ m := by
    apply Nat.le_of_not_gt
    intro small
    let Q := (List.finRange m).take (d+1)
    have len : Q.length ≤ d+1 := by simp [Q]; omega
    have fixed : Sufficient s.c s.R s.vote Q := by
      apply sufficient_iff_covers.mpr
      intro i j edge
      obtain ⟨x,y,hx,hy,tr,_⟩ := edge
      have miss (a : Fin m) (ha : a ∉ Q) : d+1 ≤ a.val := by
        apply Nat.le_of_not_gt
        intro lt
        have bound : a.val < ((List.finRange m).take (d+1)).length := by
          rw [List.length_take,List.length_finRange]; omega
        apply ha
        have this := List.getElem_mem (l := (List.finRange m).take (d+1)) bound
        simpa [Q,List.getElem_take,List.getElem_finRange] using this
      by_cases hi : i ∈ Q
      · exact .inl hi
      by_cases hj : j ∈ Q
      · exact .inr hj
      have := miss i hi
      have := miss j hj
      exact False.elim (tr.distinct (Fin.ext (by omega)))
    exact hard ((two_batch_of_sufficient fixed).mono len)
  have many : s.Many (d+1) := by
    intro Q len
    apply Classical.byContradiction
    intro no
    have small (i) (hi : i ∉ Q) : s.c i = 1 := by
      have := s.pos i
      have : ¬ 2 ≤ s.c i := fun big => no ⟨i,hi,big⟩
      omega
    exact hard ((two_batch_of_sufficient (hide_units small)).mono len)
  exact ⟨deep,room,many,screen tree (by omega) (fun Q len => many Q (by omega)),
    fun plan => hard (batches plan)⟩

/-- Supply the implication on triples to recover a two-batch upper bound. -/
theorem of_check (tree : AdaptiveAtMost s.c s.R s.vote d)
    (check : 3 ≤ d → d+3 ≤ m → s.Many (d+1) →
      Screen s.family s.big [] [] d → Plan s.family s.big (d+1)) :
    TwoBatchAtMost s.c s.R s.vote (d+1) := by
  apply Classical.byContradiction
  intro hard
  obtain ⟨deep,room,many,pass,no⟩ := obstruction tree hard
  exact no (check deep room many pass)

#print axioms Transfers.DisjointSupport.hide_units
#print axioms obstruction
#print axioms of_check

end Problem
end Transfers.DisjointSupport
