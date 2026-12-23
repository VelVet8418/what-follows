import FourReplies
import GapSharp

/-!
# A one-step increase and decrease in optimal sequential cost

At z = 1, three passing rows agree on A = 14+p.sum+t and E = 2, and place
one final unit at F, G or H. A restricted set of opposite neighbours
already defeats depth four. Repeated and branch-dependent queries are
allowed. The finite calculation only concerns the base pairs at zero growth.
-/
namespace Transfers.Four

private abbrev Duel := Row 8 × Row 8

private def f := row 14 0 0 0 2 1 0 0
private def g := row 14 0 0 0 2 0 1 0
private def h := row 14 0 0 0 2 0 0 1

private def duels : List Duel :=
  [(h,row 13 0 1 0 2 0 0 1),
   (h,row 14 1 0 0 1 0 0 1),
   (h,row 14 1 0 0 2 0 0 0),
   (h,row 14 0 0 1 2 0 0 0),
   (g,row 13 0 0 1 2 0 1 0),
   (g,row 13 0 0 0 2 1 1 0),
   (g,row 14 1 0 0 1 0 1 0),
   (g,row 14 0 0 0 1 0 1 1),
   (g,row 14 0 1 0 2 0 0 0),
   (f,row 13 0 1 0 2 1 0 0),
   (f,row 14 0 0 1 1 1 0 0),
   (f,row 14 0 0 0 1 1 0 1),
   (f,row 14 1 0 0 2 0 0 0)]

private def branch (L : List Duel) (i : Fin 8) (v : Nat) :=
  L.filter fun p => decide (p.1 i = v ∧ p.2 i = v)

private def stuck : Nat → List Duel → Bool
  | 0, L => !L.isEmpty
  | d+1, L => !L.isEmpty && (List.finRange 8).all fun i =>
    [0,1,2,14].any fun v => stuck d (branch L i v)

private theorem present {d : Nat} {L : List Duel} (hard : stuck d L = true) :
    ∃ p, p ∈ L := by
  cases L with
  | nil => cases d <;> simp [stuck] at hard
  | cons p _ => exact ⟨p,List.mem_cons_self⟩

private theorem too_short {s : Rise} {d t : Nat} {L : List Duel} {T : Tree 8}
    (hard : stuck d L = true)
    (run : ∀ p ∈ L, T.eval (lift s t 0 p.1) = true ∧ T.eval (lift s t 0 p.2) = false ∧
        (T.path (lift s t 0 p.1)).length ≤ d) : False := by
  induction d generalizing L T with
  | zero =>
    obtain ⟨p,hp⟩ := present hard
    obtain ⟨yes,no,len⟩ := run p hp
    cases T with
    | leaf v => simp [Tree.eval] at yes no; simp [yes] at no
    | ask i next => simp [Tree.path] at len
  | succ d ih =>
    cases T with
    | leaf v =>
      obtain ⟨p,hp⟩ := present hard
      obtain ⟨yes,no,_⟩ := run p hp
      simp [Tree.eval] at yes no
      simp [yes] at no
    | ask i next =>
      rw [stuck,Bool.and_eq_true] at hard
      obtain ⟨v,_,bad⟩ := List.any_eq_true.mp (List.all_eq_true.mp hard.2 i (List.mem_finRange i))
      apply ih (T := next (if i = 0 then v+(s.sum+t) else v)) bad
      intro p hp
      obtain ⟨mem,same⟩ := List.mem_filter.mp hp
      obtain ⟨a,b⟩ := of_decide_eq_true same
      obtain ⟨yes,no,len⟩ := run p mem
      simp only [Tree.eval,Tree.path,List.length_cons,lift,add,a,b] at yes no len
      have step : v + gain s t 0 i = (if i = 0 then v+(s.sum+t) else v) := by
        have none : delta s 0 = 0 := rfl
        by_cases eq : i = 0 <;> simp [gain,eq,none]
      rw [step] at yes no len
      exact ⟨yes,no,Nat.le_of_succ_le_succ len⟩

private theorem valid : ∀ p ∈ duels,
    ((∀ i ∈ List.finRange 8, p.1 i ≤ cap zero 0 1 i ∧ p.2 i ≤ cap zero 0 1 i) ∧
    total p.1 = 17 ∧ total p.2 = 17 ∧ test zero 0 1 p.1 = true ∧ test zero 0 1 p.2 = false ∧
    (p.1 1 + p.1 2 + p.1 3 = 0 ∧ rest p.1 = 3 ∧ p.1 4 = 2)) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem hard : stuck 4 duels = true := by
  decide +kernel

private theorem middle_pass (s : Rise) (t : Nat) {x : Row 8}
    (base : OK zero 0 1 x) (sample : x 1 + x 2 + x 3 = 0 ∧ rest x = 3 ∧ x 4 = 2) :
    result s t 1 (lift s t 0 x) = true := by
  rw [classify (lift_ok s t 0 0 base)]
  refine .inr (.inl ?_)
  have same (i : Fin 8) (h : i ≠ 0) : lift s t 0 x i = x i := by
    simp [lift,add,gain,h]
  have eq : rest (lift s t 0 x) = rest x := by simp [rest,same]
  rw [same 1 (by decide),same 2 (by decide),same 3 (by decide),eq,same 4 (by decide),
    sample.1,sample.2.1,sample.2.2]
  exact ⟨by decide,.inr (.inl ⟨rfl,.inl rfl⟩)⟩

theorem fifth {s : Rise} {t n : Nat}
    (ok : AdaptiveAtMost (cap s t 1) (17+s.sum+t) (result s t 1) n) : 5 ≤ n := by
  apply Classical.byContradiction
  intro small
  obtain ⟨T,solves,bound⟩ := ok
  apply too_short (T := T) (s := s) (t := t) hard
  intro p mem
  obtain ⟨fits,sx,sy,_,no,sample⟩ := valid p mem
  have x : OK zero 0 1 p.1 := ⟨fun i => (fits i (List.mem_finRange _)).1,sx⟩
  have y : OK zero 0 1 p.2 := ⟨fun i => (fits i (List.mem_finRange _)).2,sy⟩
  have u := lift_ok s t 0 0 x
  have v := lift_ok s t 0 0 y
  exact ⟨(solves _ u).trans (middle_pass s t x sample),
    (solves _ v).trans (fail s t 0 0 y no),Nat.le_trans (bound _ u) (by omega)⟩

theorem positive (p : Rise) (t z : Nat) : ∀ i, 0 < cap p t z i := by
  intro i
  rcases cases8 i with eq|eq|eq|eq|eq|eq|eq|eq <;> rw [eq]
  · change 0 < 15+p.sum+t+z
    omega
  · change 0 < 8+p.b
    omega
  · change 0 < 6+p.c
    omega
  · change 0 < 4+p.d
    omega
  all_goals exact Nat.succ_pos _

/-- All four optima, for unbounded first and second totals. -/
theorem family (p : Rise) (t z : Nat) :
    Gap.Exact (cap p t z) (17+p.sum+t) (result p t z) (List.finRange 8) (depth z) 6 := by
  have lower (q : List (Fin 8)) (ok : Sufficient (cap p t z) (17+p.sum+t) (result p t z) q) :
      6 ≤ q.length := batch_lower (two_batch_of_sufficient ok)
  refine ⟨⟨adaptive p t z,?_⟩,⟨two_batch_of_sufficient (fixed p t z),fun _ h => batch_lower h⟩,
    ⟨lower,_,fixed p t z,rfl⟩,?_,?_⟩
  · intro d h
    unfold depth
    split
    · rename_i hz
      subst z
      exact fifth h
    have := batch_lower (p := p) (t := t) (z := z) (three_peak_from_adaptive (R := 17+p.sum+t)
      (u := 16+(p.sum : Int)+t) (v := 16+(p.sum : Int)+z) (positive p t z) h)
    omega
  · exact fixed p t z
  · intro n h
    have le := lower _ h
    rw [List.length_take] at le
    omega

theorem three_books (p : Rise) (t : Nat) :
    Gap.Exact (cap p t 0) (17+p.sum+t) (result p t 0) (List.finRange 8) 4 6 ∧
    Gap.Exact (cap p t 1) (17+p.sum+t) (result p t 1) (List.finRange 8) 5 6 ∧
    Gap.Exact (cap p t 2) (17+p.sum+t) (result p t 2) (List.finRange 8) 4 6 :=
  ⟨family p t 0,family p t 1,family p t 2⟩

#print axioms fifth
#print axioms family
#print axioms three_books

end Transfers.Four
