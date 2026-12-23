import SupportProbe

/-!
# Every sufficiently shallow correct tree passes the support screen

Before the second positive the adversary uses full capacity on a
positive branch. Repeated queries are removed one at a time.
-/
namespace Transfers.DisjointSupport.Problem

variable {m d : Nat} {s : Problem m} {t : Tree m}
variable {I J E : List (Fin m)} {i j : Fin m}

def paint (s : Problem m) (J : List (Fin m)) : Row m :=
  fun i => if i ∈ J then s.c i else 0

def Many (s : Problem m) (d : Nat) : Prop :=
  ∀ Q : List (Fin m), Q.length ≤ d → ∃ a, a ∉ Q ∧ s.big a

theorem on_support (ok : s.family E) (matchE : Matches I J E)
    (sub : J ⊆ I) (few : J.length ≤ 1) :
    ∃ x, s.OK x ∧ s.Yes x ∧ Agree I x (s.paint J) ∧ ∀ a, a ∈ E ↔ 0 < x a := by
  have realise : ∃ x, s.OK x ∧ s.Yes x ∧ (∀ i ∈ J, x i = s.c i) ∧ ∀ a, a ∈ E ↔ 0 < x a := by
    cases J with
    | nil =>
      obtain ⟨x,hx,yes,mem⟩ := ok.realize s.sep
      exact ⟨x,hx,yes,by simp,mem⟩
    | cons i tail =>
      have hi := (matchE i (sub List.mem_cons_self)).mpr List.mem_cons_self
      obtain ⟨x,hx,yes,full,mem⟩ := first_full ok hi
      have emp : tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at few; omega)
      exact ⟨x,hx,yes,by simp [emp,full],mem⟩
  obtain ⟨x,hx,yes,full,mem⟩ := realise
  refine ⟨x,hx,yes,?_,mem⟩
  intro a ha
  by_cases hj : a ∈ J
  · simp [paint,hj,full a hj]
  have z : x a = 0 :=
    Nat.eq_zero_of_not_pos (fun pos => hj ((matchE a ha).mp ((mem a).mpr pos)))
  simp [paint,hj,z]

theorem hidden_pair (ok : s.family E) (matchE : Matches I J E) (few : J.length ≤ 1) :
    ∃ i l, i ≠ l ∧ i ∉ I ∧ l ∉ I ∧ i ∈ E ∧ l ∈ E := by
  obtain ⟨i,hi,miss⟩ := untouched (Q := J) ok.nd (by rw [ok.len]; omega)
  obtain ⟨l,hl,hole⟩ := untouched (Q := i :: J) ok.nd (by
    rw [ok.len,List.length_cons]; omega)
  rw [List.mem_cons,not_or] at hole
  exact ⟨i,l,Ne.symm hole.1,fun a => miss ((matchE _ a).mp hi),
    fun a => hole.2 ((matchE _ a).mp hl),hi,hl⟩

theorem need (run : s.Branch t I (s.paint J) d)
    (sub : J ⊆ I) (few : J.length ≤ 1)
    (short : I.length + d + 2 ≤ m) (many : s.Many (I.length+d)) :
    Screen s.family s.big I J d := by
  induction t generalizing I J d with
  | leaf value =>
    apply Screen.stop
    intro E ok matchE j miss
    obtain ⟨x,hx,yes,agree,mem⟩ := on_support ok matchE sub few
    obtain ⟨i,l,il,hi,hl,pi,pl⟩ := hidden_pair ok matchE few
    obtain ⟨a,ha,large⟩ := many I (by omega)
    have cert : s.Cert x I := by
      intro y hy same
      have ay : Agree I y (s.paint J) := fun b hb => (same b hb).symm.trans (agree b hb)
      exact (run y hy ay).1.symm.trans ((run x hx agree).1.trans yes)
    apply Decidable.byContradiction
    intro hole
    have zero := Nat.eq_zero_of_not_pos (fun pos => hole ((mem j).mpr pos))
    exact cert.mixed s.sep hx s.pos il ((mem i).mp pi) ((mem l).mp pl) zero large hi hl miss ha
  | ask j next ih =>
    by_cases repeated : j ∈ I
    · have reduced : s.Branch (next (s.paint J j)) I (s.paint J) d := by
        intro x hx ax
        obtain ⟨out,len⟩ := run x hx ax
        rw [Tree.eval,ax j repeated] at out
        rw [Tree.path,ax j repeated,List.length_cons] at len
        exact ⟨out,by omega⟩
      exact ih _ reduced sub few short many
    cases d with
    | zero =>
      apply Screen.stop
      intro E ok matchE
      obtain ⟨x,hx,_,agree,_⟩ := on_support ok matchE sub few
      have len := (run x hx agree).2
      rw [Tree.path,List.length_cons] at len
      omega
    | succ d =>
      have smaller : (j :: I).length + d + 2 ≤ m := by rw [List.length_cons]; omega
      have left : s.Many ((j :: I).length+d) := by
        rw [show (j :: I).length+d = I.length+(d+1) by rw [List.length_cons]; omega]
        exact many
      have no := ih _ (child run (r := s.paint J) (fun _ _ => rfl))
        (fun _ h => List.mem_cons_of_mem _ (sub h)) few smaller left
      cases J with
      | nil =>
        have same : Agree I (s.paint []) (s.paint [j]) := by
          intro a ha
          have ne : a ≠ j := fun eq => repeated (eq ▸ ha)
          simp [paint,ne]
        exact .first repeated no (ih _ (child run same) (by simp) (by simp) smaller left)
      | cons i tail =>
        have emp : tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at few; omega)
        subst tail
        have hi := sub List.mem_cons_self
        apply Screen.second repeated no
        refine pair_needed (List.mem_cons_of_mem j hi) List.mem_cons_self smaller ?_
        intro b
        have same : Agree I (s.paint [i]) (s.two i j b) := by
          intro a ha
          have ne : a ≠ j := fun eq => repeated (eq ▸ ha)
          simp [paint,two,ne]
          split
          · next eq => rw [eq]
          rfl
        exact ⟨_,child run same⟩

/-- The necessary condition on the family of passing supports. -/
theorem screen (tree : AdaptiveAtMost s.c s.R s.vote d) (short : d+2 ≤ m)
    (many : s.Many d) : Screen s.family s.big [] [] d := by
  obtain ⟨t,solve,bound⟩ := tree
  have run : s.Branch t [] (s.paint []) d :=
    fun x hx _ => ⟨solve x hx,bound x hx⟩
  exact need run (by simp) (by simp) (by simpa using short) (by simpa using many)

#print axioms on_support
#print axioms need
#print axioms screen

end Transfers.DisjointSupport.Problem
