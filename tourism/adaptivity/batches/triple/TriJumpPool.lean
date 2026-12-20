import TriJumpCross

/-!
# Moving a list of companions

K lists the movable companions, C the fixed companions and G the
ordinary places. A successful final pair can move the boundary roles,
while all companions keep their values, with multiplicity.
-/

namespace Transfers.Triple.Jump

variable {m R t b d : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U : List (Fin m)} {P : List Nat} {i j g f p : Fin m}

structure Pool (c z : Row m) (i j : Fin m) (A K C G : List (Fin m)) : Prop where
  nd : (j :: i :: (K ++ G)).Nodup
  split : (K ++ C).Perm A
  fixed : ∀ a ∈ C, a ∉ j :: i :: (K ++ G)
  bound : ∀ a ∈ K, z a ≤ c i
  room : ∀ a ∈ i :: (K ++ G), c i ≤ c a

structure Ends (c z : Row m) (R : Nat) (u : Int) (i j : Fin m)
    (A : List (Fin m)) (t : Nat) (C M : List (Fin m)) (x y : Row m)
    (g f : Fin m) (D : List (Fin m)) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  cut : One.Cut x 3 t u (g :: D)
  raised : One.Cut y 3 t (u + 1) (g :: D)
  att : t ∈ (g :: D).map x
  xg : x g = z i
  yg : y g = z i + 1
  xvals : (D.map x).Perm (A.map z)
  yvals : (D.map y).Perm (A.map z)
  fixed : ∀ a ∈ C, a ∈ D
  inside : ∀ a ∈ D, a ∈ j :: M ∨ a ∈ C
  off : ∀ a, a ∉ j :: M → x a = z a ∧ y a = z a
  step : Transfer f g x y
  gf : g ∈ j :: M ∧ f ∈ j :: M
  spare : f ∉ D

theorem Pool.small (pool : Pool c z i j A K C G) (jump : Cross c z 3 u i j A t)
    (a) (ha : a ∈ G) : z a ≤ t := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp pool.nd).2)
  have inc : a ∈ K ++ G := List.mem_append_right _ ha
  apply jump.small a (fun eq => nd.1 (eq ▸ inc))
  intro aa
  rcases List.mem_append.mp (pool.split.mem_iff.mpr aa) with ak | ac
  · exact (List.nodup_append.mp nd.2).2.2 a ak a ha rfl
  · exact pool.fixed a ac (List.mem_cons_of_mem j (List.mem_cons_of_mem i inc))

/-- Separate the replies reproducing K, allowing ties with ordinary entries. -/
private theorem shape (jump : Cross c z 3 u i j A t) (pool : Pool c z i j A K C G)
    (perm : (g :: f :: L).Perm (j :: i :: (K ++ G)))
    (vals : (L.map r).Perm (K.map z ++ P))
    (sm : ∀ n ∈ P, n ≤ t) (off : ∀ a, a ∉ j :: i :: (K ++ G) → r a = z a) :
    ∃ D, (g :: D).Nodup ∧ f ∉ D ∧ C ⊆ D ∧
      (∀ a ∈ D, a ∈ j :: i :: (K ++ G) ∨ a ∈ C) ∧
      ∀ x : Row m, x f ≤ t → (∀ a, a ≠ g → a ≠ f → x a = r a) →
        (D.map x).Perm (A.map z) ∧ ∀ a, a ∉ g :: D → x a ≤ t := by
  obtain ⟨B, T, split, saved, rest⟩ := split_values vals
  have nd := perm.nodup_iff.mpr pool.nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have sub (a : Fin m) (ha : a ∈ B) : a ∈ L := split.subset (List.mem_append_left _ ha)
  have inside (a : Fin m) (ha : a ∈ B) : a ∈ j :: i :: (K ++ G) :=
    perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub a ha)))
  have nB := (List.nodup_append.mp (split.nodup_iff.mpr nd.2.2)).1
  have nC := (List.nodup_append.mp (pool.split.nodup_iff.mpr jump.nd)).2.1
  have trim (a : Fin m) (ha : a ∈ C) : a ≠ g ∧ a ≠ f := by
    have h := pool.fixed a ha
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at h
    exact ⟨h.1, h.2.1⟩
  refine ⟨B ++ C, ?_, ?_, (fun {a} ha => List.mem_append_right _ ha), ?_, ?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro e
      rcases List.mem_append.mp e with gb | gc
      · exact nd.1.2 (sub g gb)
      · exact (trim g gc).1 rfl
    · apply List.nodup_append.mpr
      refine ⟨nB, nC, ?_⟩
      intro a ab b bc eq
      subst b
      exact pool.fixed a bc (inside a ab)
  · intro e
    rcases List.mem_append.mp e with fb | fc
    · exact nd.2.1 (sub f fb)
    · exact (trim f fc).2 rfl
  · intro a ha
    exact (List.mem_append.mp ha).imp (inside a) id
  · intro x xf same
    have fixed (a : Fin m) (ha : a ∈ B) : x a = r a :=
      same a (fun eq => nd.1.2 (eq ▸ sub a ha)) (fun eq => nd.2.1 (eq ▸ sub a ha))
    have savedC (a : Fin m) (ha : a ∈ C) : x a = z a :=
      (same a (trim a ha).1 (trim a ha).2).trans (off a (pool.fixed a ha))
    constructor
    · rw [List.map_append, List.map_congr_left fixed, saved,
        List.map_congr_left savedC, ← List.map_append]
      exact pool.split.map z
    · intro a ha
      simp only [List.mem_cons, List.mem_append, not_or] at ha
      by_cases af : a = f
      · subst a
        exact xf
      rw [same a ha.1 af]
      by_cases al : a ∈ L
      · apply sm
        rw [← rest]
        exact List.mem_map_of_mem
          ((List.mem_append.mp (split.mem_iff.mpr al)).resolve_left ha.2.1)
      · have outside : a ∉ j :: i :: (K ++ G) := by
          rw [← perm.mem_iff]
          simp [ha.1, af, al]
        rw [off a outside]
        apply jump.small a (fun eq => outside (by simp [eq]))
        intro aa
        have ak := (List.mem_append.mp (pool.split.mem_iff.mpr aa)).resolve_right ha.2.2
        exact outside (by simp [ak])

/-- Fill the two free places for either kind of list rule. -/
theorem complete (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (pool : Pool c z i j A K C G)
    (perm : (g :: f :: L).Perm (j :: i :: (K ++ G)))
    (vals : (L.map r).Perm (K.map z ++ P))
    (sm : ∀ n ∈ P, n ≤ t) (off : ∀ a, a ∉ j :: i :: (K ++ G) → r a = z a)
    (fit : ∀ a ∈ L, r a ≤ c a)
    (cg : c i ≤ c g) (pos : 0 < b) (hb : b ≤ t) (bf : b ≤ c f)
    (sum : ((j :: i :: (K ++ G)).map z).sum = z i + b + (L.map r).sum) :
    ∃ x y D, Ends c z R u i j A t C (i :: (K ++ G)) x y g f D ∧ x f = b ∧
      y f = b - 1 ∧ ∀ a, a ≠ g → a ≠ f → x a = r a ∧ y a = r a := by
  have space := jump.room
  obtain ⟨x, hx, xg, xf, xo⟩ := fill_pair hz pool.nd perm off fit (by omega) bf sum
  obtain ⟨y, hy, yg, yf, yo⟩ := fill_pair (s := z i + 1) (t := b - 1)
    hz pool.nd perm off fit (by omega) (by omega) (by omega)
  obtain ⟨D, ndD, spare, sub, inside, make⟩ := shape jump pool perm vals sm off
  obtain ⟨px, sx⟩ := make x (by omega) xo
  obtain ⟨py, sy⟩ := make y (by omega) yo
  have cx : One.Cut x 3 t u (g :: D) := by
    simpa using One.cut_from_perm (b := 0) jump ndD px xg sx
  have cy : One.Cut y 3 t (u + 1) (g :: D) := by
    simpa using One.cut_from_perm (b := 1) jump ndD py yg sy
  have att : t ∈ (g :: D).map x := by
    rw [List.map_cons, xg]
    exact (px.cons _).mem_iff.mpr jump.att
  have unchanged (a : Fin m) (away : a ∉ j :: i :: (K ++ G)) : x a = z a ∧ y a = z a := by
    have ha := away
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at ha
    exact ⟨(xo a ha.1 ha.2.1).trans (off a away), (yo a ha.1 ha.2.1).trans (off a away)⟩
  have fg : f ≠ g := fun e =>
    (List.nodup_cons.mp (perm.nodup_iff.mpr pool.nd)).1 (by simp [e])
  have step : Transfer f g x y :=
    ⟨fg, by omega, yg.trans (congrArg (· + 1) xg.symm),
      fun a af ag => (xo a ag af).trans (yo a ag af).symm⟩
  exact ⟨x, y, D, ⟨hx, hy, cx, cy, att, xg, yg, px, py, fun _ ha => sub ha, inside, unchanged,
    step, ⟨perm.mem_iff.mp List.mem_cons_self,
      perm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)⟩, spare⟩, xf, yf,
    fun a ag af => ⟨xo a ag af, yo a ag af⟩⟩

#print axioms complete

end Transfers.Triple.Jump
