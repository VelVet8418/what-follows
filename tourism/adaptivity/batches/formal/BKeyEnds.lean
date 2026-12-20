import BKeyState

/-!
# The final two free positions

Write T = t+1. Give one free place t or T and put the remaining mass
in the other. A still pending zero requires both designated candidates
to be free, and in that case the remaining mass is exactly T.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c z r x y : Row m} {R A t S : Nat} {u : Int}
variable {V F : List (Fin m)} {a j h h' l p q : Fin m} {mobile held : Bool}

/-- Every entry except one is at most t. -/
theorem loses (a : Fin m) (ord : t ≤ A) (cap : (↑(A + t) : Int) ≤ u)
    (owner : x a ≤ A) (low : ∀ k, k ≠ a → x k ≤ t) : ¬ Above x u := by
  rintro ⟨i, j, ij, pass⟩
  by_cases ia : i = a
  · subst i
    have := low j ij.symm
    omega
  have := low i ia
  by_cases ja : j = a
  · subst j
    omega
  have := low j ja
  omega

/-- Both rows keep the companion l. The passing first row uses a
    specified split with every other entry at most t+1. -/
structure Ends (c z : Row m) (R : Nat) (u : Int) (V : List (Fin m))
    (a h h' l : Fin m) (A t : Nat) (x y : Row m) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  fail : ¬ Above x u
  pass : Above y u
  off : ∀ k, k ∉ V → x k = z k ∧ y k = z k
  member : l = a ∨ l ∈ V
  fixed : t + 1 < A → l = a
  xl : x l = A
  yl : y l = A
  small : ∀ k, k ≠ l → x k ≤ t ∧ y k ≤ t + 1
  zero : h = h' ∨ y h = 0 ∨ y h' = 0

private theorem fill_blanks {w v : Nat} (box : ∀ k, r k ≤ c k) (pq : p ≠ q)
    (rp : r p = 0) (rq : r q = 0) (fp : w ≤ c p) (fq : v ≤ c q)
    (mass : total r + w + v = R) :
    ∃ x, Feasible c R x ∧ x p = w ∧ x q = v ∧
      ∀ k, k ≠ p → k ≠ q → x k = r k := by
  let x := answerAt (answerAt r p w) q v
  have xp : x p = w := by simp [x, answerAt, pq]
  have xq : x q = v := by simp [x, answerAt]
  have off (k) (kp : k ≠ p) (kq : k ≠ q) : x k = r k := by
    simp [x, answerAt, kp, kq]
  refine ⟨x, ⟨?_, ?_⟩, xp, xq, off⟩
  · intro k
    by_cases kp : k = p
    · subst k; exact xp ▸ fp
    by_cases kq : k = q
    · subst k; exact xq ▸ fq
    rw [off k kp kq]
    exact box k
  · have empty : answerAt r p w q = 0 := by simp [answerAt, pq.symm, rq]
    unfold x
    rw [total_answer empty, total_answer rp]
    exact mass

private theorem finish (lim : Limits c u V j A t)
    (st : State c z R V F a j h h' l A t S mobile held r)
    (places : [p, q].Perm F) (high : p ≠ j) :
    ∃ x y, (∃ l, Ends c z R u V a h h' l A t x y) ∧
      ∀ k, k ≠ p → k ≠ q → x k = r k ∧ y k = r k := by
  have count : F.length = 2 := places.length_eq.symm
  have first : p ∈ F := places.subset (by simp)
  have second : q ∈ F := places.subset (by simp)
  have pq : p ≠ q := by simpa using places.symm.nodup st.nd
  have capP := lim.high p (st.sub first) high
  have capQ := lim.pos q
  have done : mobile = false := by
    cases mobile with
    | false => rfl
    | true =>
      have := (st.owner.waiting rfl).2
      omega
  obtain ⟨ml, rl, home, fixed⟩ := st.owner.fixed done
  have lp : l ≠ p := fun e => ml (e ▸ first)
  have lq : l ≠ q := fun e => ml (e ▸ second)
  have rp := st.blank p first
  have rq := st.blank q second
  have sum : H c F t = min (c p) t + min (c q) t := by
    unfold H
    rw [← (places.map _).sum_nat]
    simp
  have mass := st.mass
  have lower := st.lower
  have upper := st.upper
  rw [done, due_no] at mass upper
  have pos := lim.tpos
  have qfit : S - t ≤ min (c q) t := by omega
  obtain ⟨x, hx, xp, xq, xo⟩ := fill_blanks (R := R) (w := t) (v := S - t) st.box pq rp rq
    (by omega) (by omega) (by omega)
  obtain ⟨y, hy, yp, yq, yo⟩ := fill_blanks (R := R) (w := t + 1) (v := S - (t + 1)) st.box
    pq rp rq capP (by omega) (by omega)
  have xl := (xo l lp lq).trans rl
  have yl := (yo l lp lq).trans rl
  have small (k) (kl : k ≠ l) : x k ≤ t ∧ y k ≤ t + 1 := by
    by_cases eq : k = p
    · subst k; omega
    by_cases eq' : k = q
    · subst k; omega
    rw [xo k eq eq', yo k eq eq']
    have := st.owner.small k (.inr kl)
    omega
  have no := loses l lim.order (Int.le_of_eq lim.cap) (Nat.le_of_eq xl)
    (fun k hk => (small k hk).1)
  have yes : Above y u := ⟨l, p, lp, by have := lim.cap; omega⟩
  refine ⟨x, y, ⟨l, hx, hy, no, yes, ?_, home, fixed, xl, yl, small, ?_⟩,
    fun k kp kq => ⟨xo k kp kq, yo k kp kq⟩⟩
  · intro k hk
    have kp : k ≠ p := fun e => hk (e ▸ st.sub first)
    have kq : k ≠ q := fun e => hk (e ▸ st.sub second)
    exact ⟨(xo k kp kq).trans (st.off k hk), (yo k kp kq).trans (st.off k hk)⟩
  · cases held with
    | true =>
      obtain ⟨ne, hF, hF', _, _⟩ := st.mark.waiting rfl
      have hz : y q = 0 := by simp only [due_yes] at upper; omega
      have possibilities : h = p ∨ h = q := by simpa using places.mem_iff.mpr hF
      have alternatives : h' = p ∨ h' = q := by simpa using places.mem_iff.mpr hF'
      rcases possibilities with e | e
      · have e' := alternatives.resolve_left (fun eq => ne (e.trans eq.symm))
        exact .inr (.inr (by rw [e', hz]))
      · exact .inr (.inl (by rw [e, hz]))
    | false =>
      have keep (k) (hk : k ∉ F) : y k = r k :=
        yo k (fun e => hk (e ▸ first)) (fun e => hk (e ▸ second))
      rcases st.mark.fixed rfl with same | ⟨away, zero⟩ | ⟨away, zero⟩
      · exact .inl same
      · exact .inr (.inl ((keep _ away).trans zero))
      · exact .inr (.inr ((keep _ away).trans zero))

theorem State.play (lim : Limits c u V j A t)
    (st : State c z R V F a j h h' l A t S mobile held r) (two : 2 ≤ F.length) :
    Plays F r (fun x y => ∃ l, Ends c z R u V a h h' l A t x y) := by
  generalize eq : F.length = n
  induction n using Nat.strongRecOn generalizing F r S mobile held l
  rename_i n ih
  by_cases last : F.length = 2
  · obtain ⟨p, Q, rfl⟩ := List.exists_cons_of_ne_nil
      (show F ≠ [] by intro e; simp [e] at last)
    rw [List.length_cons] at last
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp (show Q.length = 1 by omega)
    by_cases low : p = j
    · have high : q ≠ j := by
        have ne : p ≠ q := by simpa using st.nd
        exact fun e => ne (low.trans e.symm)
      obtain ⟨x, y, ends, off⟩ := finish lim st (List.Perm.swap p q []) high
      exact .last ⟨x, y, ends, fun k kp kq => off k kq kp⟩
    · exact .last (finish lim st (.refl _) low)
  have cont (i : Fin m) : ∃ w, i ∈ F →
      Plays (F.erase i) (answerAt r i w)
        (fun x y => ∃ l, Ends c z R u V a h h' l A t x y) := by
    by_cases hi : i ∈ F
    · obtain ⟨w, l', S', m', h', next⟩ := st.advance lim hi
      have len := List.length_erase_of_mem hi
      refine ⟨w, fun _ => ?_⟩
      apply ih (F.erase i).length (by omega) next (by omega) rfl
    · exact ⟨0, fun e => False.elim (hi e)⟩
  have nonempty : F ≠ [] := by intro e; simp [e] at two
  exact .step st.nd nonempty (fun i => (cont i).choose)
    (fun i hi => (cont i).choose_spec hi)

#print axioms State.play

end Transfers.Batch.Key
