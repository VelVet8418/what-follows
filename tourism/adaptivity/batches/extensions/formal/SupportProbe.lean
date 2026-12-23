import SupportGame

/-!
# What must a tree do after two positives?

Probe a subtree by following a prescribed sequence of replies, even if
the all-zero continuation itself is infeasible. Only feasible rows are
used when invoking the budget and correctness of the subtree.
-/
namespace Transfers.DisjointSupport.Problem

variable {m d w b : Nat} {s : Problem m} {t : Tree m}
variable {I Q : List (Fin m)} {p r x : Row m} {i j l a : Fin m}

def Branch (s : Problem m) (t : Tree m) (I : List (Fin m)) (p : Row m) (d : Nat) : Prop :=
  ∀ x, s.OK x → Agree I x p → t.eval x = s.vote x ∧ (t.path x).length ≤ d

theorem child {next : Nat → Tree m} (run : s.Branch (.ask i next) I p (d+1))
    (same : Agree I p r) :
    s.Branch (next (r i)) (i :: I) r d := by
  intro x hx agree
  obtain ⟨out,len⟩ := run x hx (fun a ha =>
    (agree a (List.mem_cons_of_mem _ ha)).trans (same a ha).symm)
  rw [Tree.eval,agree i List.mem_cons_self] at out
  rw [Tree.path,agree i List.mem_cons_self,List.length_cons] at len
  exact ⟨out,by omega⟩

theorem Branch.probe (run : s.Branch t I p d) :
    ∃ Q : List (Fin m), Q.length ≤ d ∧
      ∀ x, s.OK x → Agree (I ++ Q) x p → s.Yes x → s.Cert x (I ++ Q) := by
  induction t generalizing d I with
  | leaf value =>
    refine ⟨[],Nat.zero_le _,?_⟩
    simp only [List.append_nil]
    intro x hx ax yes y hy agree
    have ay : Agree I y p := fun a ha => (agree a ha).symm.trans (ax a ha)
    exact (run y hy ay).1.symm.trans ((run x hx ax).1.trans yes)
  | ask i next ih =>
    cases d with
    | zero =>
      refine ⟨[],Nat.zero_le _,?_⟩
      simp only [List.append_nil]
      intro x hx ax
      have := (run x hx ax).2
      rw [Tree.path,List.length_cons] at this
      omega
    | succ d =>
      obtain ⟨Q,len,good⟩ := ih (p i) (child run (r := p) (fun _ _ => rfl))
      have move : i :: I ++ Q ⊆ I ++ i :: Q := by
        intro a ha
        simp only [List.mem_append,List.mem_cons] at ha ⊢
        rcases ha with (e | e) | e
        · exact .inr (.inl e)
        · exact .inl e
        exact .inr (.inr e)
      refine ⟨i :: Q,by rw [List.length_cons]; omega,?_⟩
      intro x hx ax yes y hy agree
      exact good _ hx (fun a ha => ax a (move ha)) yes y hy (fun a ha => agree a (move ha))

def two (s : Problem m) (i j : Fin m) (b : Nat) : Row m :=
  fun z => if z = i then s.c i else if z = j then b else 0

theorem expose (answer : Reply s.c s.R s.k s.v i j l b w) (hl : l ∉ I) :
    ∃ x, s.OK x ∧ s.Yes x ∧ Agree I x (s.two i j b) ∧
      x i = s.c i ∧ x j = b ∧ x l = w ∧ ∀ a, a ∉ [i,j,l] → x a = 0 := by
  obtain ⟨x,hx,yes,xi,xj,xl,off⟩ := answer
  refine ⟨x,hx,yes,?_,xi,xj,xl,off⟩
  intro a ha
  have al : a ≠ l := fun e => hl (e ▸ ha)
  by_cases ai : a = i
  · simp [two,ai,xi]
  by_cases aj : a = j
  · rw [two,ite_eq_right ai,ite_eq_left aj,aj,xj]
  simp [two,ai,aj,off a (by simp [ai,aj,al])]

theorem of_three (hx : s.OK x) (yes : s.Yes x) (nd : [i,j,l].Nodup)
    (pi : 0 < x i) (pj : 0 < x j) (pl : 0 < x l) : s.family [i,j,l] := by
  obtain ⟨E,ok,mem⟩ := passing hx yes
  exact reorder ok nd rfl (by simp [mem,pi,pj,pl])

/-- Each possible value at j selects its own continuation. The two
lists below need not use the same value. -/
theorem pair_needed (hi : i ∈ I) (hj : j ∈ I) (short : I.length + d + 2 ≤ m)
    (run : ∀ b, ∃ t, s.Branch t I (s.two i j b) d) :
    PairPlan s.family s.big I i j d := by
  constructor
  · let w := max 2 (s.R - (s.c i + s.c j))
    obtain ⟨t,rt⟩ := run (s.R - s.c i - w)
    obtain ⟨Q,len,cert⟩ := rt.probe
    refine ⟨Q,len,?_⟩
    intro l hl ok big
    obtain ⟨x,hx,yes,ax,_,_,xl,off⟩ := expose (s := s) (heavy_reply s.sep ok big).2 hl
    obtain ⟨a,_,hole⟩ := untouched (Q := l :: (I ++ Q)) (List.nodup_finRange m) (by
      rw [List.length_cons,List.length_append,List.length_finRange]; omega)
    rw [List.mem_cons,not_or] at hole
    have ai : a ≠ i := fun e => hole.2 (List.mem_append.mpr (.inl (e.symm ▸ hi)))
    have aj : a ≠ j := fun e => hole.2 (List.mem_append.mpr (.inl (e.symm ▸ hj)))
    have zero := off a (by simp [ai,aj,hole.1])
    exact (cert x hx ax yes).split s.sep hx (by rw [xl]; omega) zero (s.pos a) hl hole.2
  obtain ⟨t,rt⟩ := run (s.c j)
  obtain ⟨Q,len,cert⟩ := rt.probe
  refine ⟨Q,len,?_⟩
  intro l a hl ha ok
  by_cases eq : a = l
  · exact eq.symm ▸ ok
  have ai : a ≠ i := fun e => ha (List.mem_append.mpr (.inl (e.symm ▸ hi)))
  have aj : a ≠ j := fun e => ha (List.mem_append.mpr (.inl (e.symm ▸ hj)))
  obtain ⟨pos,answer⟩ := full_reply s.sep ok
  obtain ⟨x,hx,yes,ax,xi,xj,xl,off⟩ := expose (s := s) answer hl
  have zero := off a (by simp [ai,aj,eq])
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx (Ne.symm eq) (by omega) (by rw [zero]; exact s.pos a)
  have pass := cert x hx ax yes y hy (Batch.transfer_agree tr hl ha)
  obtain ⟨ij,il,jl⟩ : i ≠ j ∧ i ≠ l ∧ j ≠ l := by simpa [and_assoc] using ok.nd
  exact of_three hy pass (by simp [ij,Ne.symm ai,Ne.symm aj])
    (by rw [← tr.off i il ai.symm,xi]; exact s.pos i)
    (by rw [← tr.off j jl aj.symm,xj]; exact s.pos j) (by rw [tr.gain]; omega)

#print axioms Branch.probe
#print axioms pair_needed

end Transfers.DisjointSupport.Problem
