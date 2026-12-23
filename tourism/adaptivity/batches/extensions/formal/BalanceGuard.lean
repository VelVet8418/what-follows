import BalanceCount

/-!
# A compulsory small question on a zero-reply path

Let b be a column of capacity at least R−1. Suppose a tree must ask
a question of capacity at most c b on a given input that is zero on all
larger columns. Its transcript is at least as concentrated as that of
b together with the largest d−1 columns, when these are larger than b.
The rule applies to arbitrary decision functions and to repeated questions.
-/
namespace Transfers.Balance
variable {m R k n : Nat} {c base x z : Row m} {H Q E : List (Fin m)}
  {b i : Fin m} {P : Row m → Prop} {s : Row m → Row m}

private def trim (c : Row m) (i b : Fin m) : Row m :=
  fun j => if j = i then c j else min (c j) (c b)

private theorem trim_ok (mass : R ≤ c b + 1) (seen : i ∈ E) (pos : 0 < base i) :
    OpenRow (trim c i b) R E base x ↔ OpenRow c R E base x := by
  constructor
  · rintro ⟨⟨le,eq⟩,agree⟩
    refine ⟨⟨fun j => Nat.le_trans (le j) ?_,eq⟩,agree⟩
    unfold trim
    split <;> omega
  rintro ⟨ok,agree⟩
  refine ⟨⟨?_,ok.2⟩,agree⟩
  intro j
  by_cases ne : j = i
  · simpa [trim,ne] using ok.1 i
  have unique : [j,i].Nodup := by simp [ne]
  have total := total_eq_partial_add unique x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at total
  have := agree _ seen
  have := ok.2
  have := ok.1 j
  simp only [trim,ne,↓reduceIte]
  omega

/-- Once any larger position has a positive reply, all free capacities
can be capped at the reserved capacity. The feasible set does not change. -/
private theorem positive (T : Tree m) (mass : R ≤ c b + 1) (seen : i ∈ E)
    (pos : 0 < base i) (nd : Q.Nodup) (free : ∀ j ∈ Q, j ∉ E)
    (large : ∀ j ∈ Q, c b ≤ c j)
    (bound : Within T c R E base Q.length)
    (valid : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ u tag, Image P s c R E base Q T u tag := by
  have same (x) : OpenRow (trim c i b) R E base x ↔ OpenRow c R E base x :=
    trim_ok mass seen pos
  have top : Top (trim c i b) E Q := by
    refine ⟨nd,free,?_⟩
    intro j hj a unseen _
    have ji : j ≠ i := fun eq => free _ hj (eq.symm ▸ seen)
    have ai : a ≠ i := fun eq => unseen (eq.symm ▸ seen)
    have := large _ hj
    simp only [trim,ji,ai,↓reduceIte]
    omega
  have smaller : Within T (trim c i b) R E base Q.length :=
    fun x hx => bound x ((same x).mp hx)
  obtain ⟨u,t,h⟩ := transport T top smaller (fun x hx => (same _).mpr (valid x hx))
  exact ⟨u,t,fun x hx => (same _).mp (h.valid x hx),h.stays,h.inject,h.group⟩

private theorem cut_high (top : Top c E H) (high : ∀ j ∈ H, c b < c j)
    (fresh : i ∉ E) (big : c b < c i) (len : 0 < H.length)
    (valid : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ W u tag, Top c (i::E) W ∧ (∀ j ∈ W, c b < c j) ∧
      Remap P s c R E base (b::H) i (b::W) u tag := by
  obtain ⟨j,mem,choice,after⟩ := drop_choice top len fresh
  have jb : j ≠ b := fun eq => (Nat.lt_irrefl _ (eq ▸ high _ mem))
  have ib : i ≠ b := fun eq => (Nat.lt_irrefl _ (eq ▸ big))
  have outside : b ∉ H := fun h => Nat.lt_irrefl _ (high b h)
  have opt : i = j ∨ (i ∉ b::H ∧ c i ≤ c j) := by
    rcases choice with eq|⟨off,le⟩
    · exact .inl eq
    exact .inr ⟨by simp [ib,off],le⟩
  obtain ⟨u,t,move⟩ := remap (List.nodup_cons.mpr ⟨outside,top.nd⟩)
    (List.mem_cons_of_mem b mem) (top.free j mem) fresh opt valid
  refine ⟨_,u,t,after,fun _ hk => high _ (List.erase_subset hk),?_⟩
  simpa [List.erase_cons,Ne.symm jb,jb] using move

private theorem has_second {l : List (Fin m)} (big : c b < c i)
    (force : ∃ j ∈ i::l, c j ≤ c b) :
    ∃ j ∈ l, c j ≤ c b := by
  obtain ⟨j,hj,le⟩ := force
  rcases List.mem_cons.mp hj with rfl|inL
  · omega
  exact ⟨j,inL,le⟩

/-- An obligatory question on one distinguished path. -/
theorem reserved (T : Tree m) (mass : R ≤ c b + 1)
    (top : Top c E H) (high : ∀ j ∈ H, c b < c j)
    (prior : ∀ j ∈ E, c b < c j)
    (zero : ∀ j, c b < c j → z j = 0) (possible : OpenRow c R E base z)
    (force : ∃ j ∈ T.path z, c j ≤ c b)
    (bound : Within T c R E base (b::H).length)
    (valid : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ u tag, Image P s c R E base (b::H) T u tag := by
  induction T generalizing E H base P s with
  | leaf _ => simp [Tree.path] at force
  | ask i next ih =>
    rw [Tree.path] at force
    by_cases seen : i ∈ E
    · have same := possible.2 i seen
      have shorter : Within (next (z i)) c R E base (b::H).length := by
        intro x hx
        have le := bound x hx
        rw [Tree.path,← hx.2 _ seen,same,List.length_cons] at le
        omega
      obtain ⟨u,t,child⟩ := ih _ top high prior possible
        (has_second (prior i seen) force) shorter valid
      refine ⟨u,t,child.valid,child.stays,child.inject,?_⟩
      intro x y hx hy agree a ha
      have eq := (child.valid x hx).2 i seen
      rw [Tree.path,← eq,same] at ha
      rcases List.mem_cons.mp ha with rfl|later
      · exact eq.symm.trans ((child.valid y hy).2 _ seen)
      exact child.group _ _ hx hy agree _ later
    have down (v : Nat) {W : List (Fin m)} (len : W.length+1 = (b::H).length) :
        Within (next v) c R (i::E) (record base i v) W.length := by
      intro x hx
      obtain ⟨ok,eq⟩ := (at_reply seen).mp hx
      have le := bound x ok
      rw [Tree.path,eq,List.length_cons] at le
      omega
    have out : b ∉ H := fun h => Nat.lt_irrefl _ (high b h)
    have free : b ∉ E := fun h => Nat.lt_irrefl _ (prior b h)
    by_cases big : c b < c i
    · have later := has_second big force
      have len : 0 < H.length := by
        obtain ⟨j,hj,_⟩ := later
        have positive := List.length_pos_of_mem hj
        have le := bound _ possible
        rw [Tree.path,List.length_cons,List.length_cons] at le
        omega
      obtain ⟨W,u,t,after,tall,cut⟩ := cut_high top high seen big len valid
      have old (j) (hj : j ∈ i::E) : c b < c j := by
        rcases List.mem_cons.mp hj with rfl|h
        · exact big
        exact prior j h
      apply join seen cut
      intro v
      have sub (x) (hx : P x ∧ u x i = v) : OpenRow c R (i::E) (record base i v) (u x) :=
        (at_reply seen).mpr ⟨cut.valid x hx.1,hx.2⟩
      by_cases same : v = z i
      · subst v
        exact ih _ after tall old ((at_reply seen).mpr ⟨possible,rfl⟩) later
          (down _ cut.length) sub
      have nz : 0 < record base i v i := by
        have := zero i big
        simp only [record,↓reduceIte]
        omega
      have nd : (b::W).Nodup := List.nodup_cons.mpr
        ⟨fun h => Nat.lt_irrefl _ (tall b h),after.nd⟩
      refine positive _ mass List.mem_cons_self nz nd ?_ ?_ (down v cut.length) sub
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · exact fun mem => Nat.lt_irrefl _ (old _ mem)
        exact after.free j h
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (tall j h)
    have small : c i ≤ c b := by omega
    have skip : i ∉ H := fun h => big (high i h)
    have choice : i = b ∨ (i ∉ b::H ∧ c i ≤ c b) := by
      by_cases eq : i = b
      · exact .inl eq
      exact .inr ⟨by simp [eq,skip],small⟩
    obtain ⟨u,t,cut⟩ := remap (List.nodup_cons.mpr ⟨out,top.nd⟩)
      List.mem_cons_self free seen choice valid
    rw [List.erase_cons_head] at cut
    have after : Top c (i::E) H := by
      refine ⟨top.nd,?_,?_⟩
      · intro j hj h
        rcases List.mem_cons.mp h with rfl|mem
        · exact skip hj
        exact top.free _ hj mem
      intro j hj a away absent
      exact top.larger j hj a (fun h => away (List.mem_cons_of_mem _ h)) absent
    apply join seen cut
    intro v
    exact transport _ after (down v cut.length)
      (fun x hx => (at_reply seen).mpr ⟨cut.valid x hx.1,hx.2⟩)

#print axioms reserved

end Transfers.Balance
