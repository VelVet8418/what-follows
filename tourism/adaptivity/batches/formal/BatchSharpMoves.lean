import BatchSharpLower

/-!
# Passing patterns and their one-unit changes
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

variable {u v : Nat}

def mark (k : Fin m) (n : Nat) : Row m := fun t => if t = k then n else 0

def zero (m : Nat) : Row m := fun _ => 0

theorem hidden_mark (miss : k ∉ Q) (n : Nat) : Agree Q (mark k n) (zero m) := by
  intro t ht
  have ne : t ≠ k := fun eq => miss (eq ▸ ht)
  simp [mark, zero, ne]

private theorem assign (ik : i ≠ k) (fi : u ≤ c i) (fk : v ≤ c k) (sum : u + v = 5) :
    ∃ x, Feasible c 5 x ∧ x i = u ∧ x k = v ∧ ∀ t, t ≠ i → x t = mark k v t := by
  let x : Row m := fun t => if t = i then u else mark k v t
  have xi : x i = u := by simp [x]
  have xk : x k = v := by simp [x, ik.symm, mark]
  have off (t) (ne : t ≠ i) : x t = mark k v t := by simp [x, ne]
  refine ⟨x, ⟨?_, ?_⟩, xi, xk, off⟩
  · intro t
    by_cases ti : t = i
    · rw [ti, xi]
      exact fi
    by_cases tk : t = k
    · rw [tk, xk]
      exact fk
    simp [off t ti, mark, tk]
  · have empty (t) (mt : t ∉ [i,k]) : x t = 0 := by
      simp at mt
      simp [off t mt.1, mark, mt.2]
    rw [Batch.total_supported (by simp [ik]) empty]
    simp [xi, xk, sum]

namespace Family

variable (fam : Family c q A B C E G)
include fam

theorem swap : Family c q A C B E G :=
  ⟨fam.one, fam.len, ((List.Perm.swap B C (E :: G)).cons A).trans fam.order,
    fam.ca, fam.cc, fam.cb, fam.ce, fam.cg⟩

theorem feasible : ∃ x, Feasible c 5 x := by
  obtain ⟨x,hx,_⟩ := assign (u := 3) (v := 2) fam.bc
    (Nat.le_of_eq fam.cb.symm) (by rw [fam.cc]; decide) rfl
  exact ⟨x,hx⟩

/-- Put u units at the hidden donor i and v units at k. After moving
    one unit to j all three entries are positive. -/
private theorem move (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (mi : i ∉ Q)
    (fi : u ≤ c i) (fk : v ≤ c k) (sum : u + v = 5) (two : 2 ≤ u) (pos : 1 ≤ v)
    (same : Agree Q (mark k v) z)
    (pass : ∀ x, Feasible c 5 x → x i = u → x k = v → Pass c 4 5 x) :
    Flip c 5 (vote c 4 5) Q z i j := by
  obtain ⟨x,hx,xi,xk,off⟩ := assign ik fi fk sum
  have xj : x j = 0 := by simp [off j ij.symm, mark, jk]
  have equal : Agree Q x z :=
    fun t ht => (off t (fun e => mi (e ▸ ht))).trans (same t ht)
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ij (by omega) (by rw [xj]; exact fam.pos _)
  have yi := tr.loss
  have yj := tr.gain
  have yk := tr.off k ik.symm jk.symm
  have fail := no_three hy ij ik jk (by omega) (by omega) (by omega)
  refine ⟨x, y, hx, hy, ?_, equal, tr.off⟩
  intro eq
  exact fail (vote_true.mp (eq ▸ vote_true.mpr (pass x hx xi xk))).1

theorem high_flip (hi : high A B C i) (hk : k ∈ G) (ij : i ≠ j) (jk : j ≠ k)
    (mi : i ∉ Q) (same : Agree Q (mark k 2) z) :
    Flip c 5 (vote c 4 5) Q z i j :=
  fam.move ij (fam.ne hi hk) jk mi (fam.cap_high hi) (Nat.le_of_eq (fam.cg k hk).symm)
    rfl (by decide) (by decide) same (fun _ hx => fam.pass_pair hx hi hk)

theorem candidate_flip (hi : i ∈ G) (hk : high A B C k) (ij : i ≠ j) (jk : j ≠ k)
    (mi : i ∉ Q) (same : Agree Q (mark k 3) z) :
    Flip c 5 (vote c 4 5) Q z i j :=
  fam.move ij (fam.ne hk hi).symm jk mi (Nat.le_of_eq (fam.cg i hi).symm) (fam.cap_high hk)
    rfl (by decide) (by decide) same (fun _ hx xi xk => fam.pass_pair hx hk hi xk xi)

theorem four_flip (ma : A ∉ Q) (me : E ∉ Q) (aj : A ≠ j) (je : j ≠ E) :
    Flip c 5 (vote c 4 5) Q (zero m) A j := by
  apply fam.move aj fam.ae je ma (Nat.le_of_eq fam.ca.symm) (Nat.le_of_eq fam.ce.symm)
    rfl (by decide) (by decide) (hidden_mark me 1)
  intro x hx xa xe
  exact fam.pass_a hx xa (exhausted hx fam.ae (by omega) fam.ab.symm fam.be)
    (exhausted hx fam.ae (by omega) fam.ac.symm fam.ce_ne)

/-- With B fixed at three, both C and any candidate can carry two. -/
theorem visible_b (hb : B ∈ Q) (hi : i = C ∨ i ∈ G) (mi : i ∉ Q)
    (mj : j ∉ Q) (ij : i ≠ j) : Flip c 5 (vote c 4 5) Q (mark B 3) i j := by
  have jb : j ≠ B := fun e => mj (e ▸ hb)
  rcases hi with rfl | hg
  · apply fam.move ij fam.bc.symm jb mi (u := 2) (by rw [fam.cc]; decide)
      (Nat.le_of_eq fam.cb.symm) rfl (by decide) (by decide) (fun _ _ => rfl)
    exact fun _ hx xi xb => fam.pass_bc hx (by omega)
  · exact fam.candidate_flip hg (.inr (.inl rfl)) ij jb mi (fun _ _ => rfl)

end Family

#print axioms Family.high_flip
#print axioms Family.candidate_flip
#print axioms Family.four_flip
#print axioms Family.visible_b

end Transfers.BatchSharp
