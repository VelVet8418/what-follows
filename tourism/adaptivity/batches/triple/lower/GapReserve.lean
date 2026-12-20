import GapForce

/-!
# Reserving the zero in B and the two in O

A hidden zero in B means no member of B has been seen. A seen two
in O means all of O has been seen. We maintain these implications
after every question by changing only hidden entries.
-/
namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {q : List (Fin m)} {b j : Fin m}

structure Reserved (s : Board m) (q : List (Fin m)) (b j : Fin m) : Prop where
  hb : b ∈ s.B
  hj : j ∈ s.O
  first : ∀ i ∈ s.B, i ∈ q → b ∈ q
  last : j ∈ q → s.O ⊆ q

theorem reserve (s : Board m) (q : List (Fin m)) : ∃ b j, s.Reserved q b j := by
  have B : ∃ b ∈ s.B, ∀ i ∈ s.B, i ∈ q → b ∈ q := by
    by_cases h : ∃ b ∈ s.B, b ∈ q
    · obtain ⟨b,hb,seen⟩ := h
      exact ⟨b,hb,fun _ _ _ => seen⟩
    obtain ⟨b,hb⟩ := s.someB
    exact ⟨b,hb,fun i hi ask => False.elim (h ⟨i,hi,ask⟩)⟩
  obtain ⟨b,hb,ready⟩ := B
  by_cases h : ∃ j ∈ s.O, j ∉ q
  · obtain ⟨j,hj,hole⟩ := h
    exact ⟨b,j,hb,hj,ready,fun seen => False.elim (hole seen)⟩
  obtain ⟨j,hj⟩ := s.someO
  exact ⟨b,j,hb,hj,ready,fun _ {i} hi =>
    Decidable.byContradiction fun hole => h ⟨i,hi,hole⟩⟩

theorem swapB {b' : Fin m} (h : b ∉ q) (h' : b' ∉ q) :
    Agree q (s.rowB b j) (s.rowB b' j) := by
  intro i hi
  have ne : i ≠ b := fun e => h (e ▸ hi)
  have ne' : i ≠ b' := fun e => h' (e ▸ hi)
  simp [rowB,ne,ne']

theorem swapO {j' : Fin m} (h : j ∉ q) (h' : j' ∉ q) :
    Agree q (s.rowB b j) (s.rowB b j') := by
  intro i hi
  have ne : i ≠ j := fun e => h (e ▸ hi)
  have ne' : i ≠ j' := fun e => h' (e ▸ hi)
  simp [rowB,ne,ne']

theorem advance (r : s.Reserved q b j) (i : Fin m) :
    ∃ b' j', s.Reserved (q ++ [i]) b' j' ∧
      Agree q (s.rowB b j) (s.rowB b' j') := by
  let Q := q ++ [i]
  have inc : q ⊆ Q := fun _ h => List.mem_append.mpr (.inl h)
  obtain ⟨a,k,u⟩ := s.reserve Q
  have B : ∃ b' ∈ s.B, (∀ t ∈ s.B, t ∈ Q → b' ∈ Q) ∧
      Agree q (s.rowB b j) (s.rowB b' j) := by
    by_cases seen : b ∈ q
    · exact ⟨b,r.hb,fun _ _ _ => inc seen, fun _ _ => rfl⟩
    exact ⟨a,u.hb,u.first,swapB seen (fun ha => seen (r.first _ u.hb ha))⟩
  obtain ⟨b',hb,hfirst,agree⟩ := B
  have O : ∃ j' ∈ s.O, (j' ∈ Q → s.O ⊆ Q) ∧
      Agree q (s.rowB b' j) (s.rowB b' j') := by
    by_cases all : s.O ⊆ Q
    · exact ⟨j,r.hj,fun _ => all,fun _ _ => rfl⟩
    have old : j ∉ q := fun h => all fun _ ht => inc (r.last h ht)
    have new : k ∉ q := fun h => all (u.last (inc h))
    exact ⟨k,u.hj,u.last,swapO old new⟩
  obtain ⟨j',hj,hlast,same⟩ := O
  exact ⟨b',j',⟨hb,hj,hfirst,hlast⟩,fun t h => (agree t h).trans (same t h)⟩

/-- A real input realizes the adversary's replies along the entire path. -/
theorem play (t : Tree m) (r : s.Reserved q b j) :
    ∃ b' j', s.Reserved (q ++ t.path (s.rowB b' j')) b' j' ∧
      Agree q (s.rowB b j) (s.rowB b' j') := by
  induction t generalizing q b j with
  | leaf answer =>
    exact ⟨b,j,by simpa [Tree.path] using r,fun _ _ => rfl⟩
  | ask i next ih =>
    obtain ⟨a,k,u,eq⟩ := advance r i
    obtain ⟨b',j',last,same⟩ := ih (s.rowB a k i) u
    have hi := same i (by simp)
    refine ⟨b',j',?_,?_⟩
    · rw [Tree.path,← hi]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using last
    · exact fun z hz => (eq z hz).trans (same z (List.mem_append.mpr (.inl hz)))

private theorem path_equal (t : Tree m) (x y : Row m) (same : Agree (t.path x) x y) :
    t.eval x = t.eval y := by
  induction t with
  | leaf answer => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval,Tree.eval,← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem i hk))

theorem gate_required (hb : b ∈ s.B) (hj : j ∈ s.O)
    (short : q.length < s.cost) (cert : s.Forces (s.rowB b j) q) :
    s.g ∈ q ∧ j ∈ q ∧ ∀ i ∈ s.B, i ≠ b → i ∈ q := by
  obtain ⟨ok,yes⟩ := second_pattern hb hj
  have must := fun i => required (i := i) ok yes short cert
  exact ⟨must _ (by rw [atGate hj]; decide),must _ (by simp [rowB]),
    fun i hi ne => must _ (by rw [atB hj hi ne]; omega)⟩

theorem tree_lower {n : Nat} (ok : AdaptiveAtMost s.c s.R s.answer n) : s.depth ≤ n := by
  obtain ⟨t,solve,costed⟩ := ok
  obtain ⟨i,k,init⟩ := s.reserve []
  obtain ⟨b,j,r,_⟩ := play t init
  let x := s.rowB b j
  let Q := t.path x
  change s.Reserved Q b j at r
  obtain ⟨valid,yes⟩ := second_pattern r.hb r.hj
  have len : Q.length ≤ n := costed _ valid
  by_cases enough : s.cost ≤ Q.length
  · unfold depth cost at *
    omega
  have cert : s.Forces x Q := by
    intro y hy same
    change s.answer y = true
    rw [← solve _ hy,← path_equal t x y same,solve x valid]
    exact yes
  obtain ⟨g,seen,rest⟩ := gate_required r.hb r.hj (Nat.lt_of_not_ge enough) cert
  obtain ⟨a,ha,other⟩ := untouched (Q := [b]) s.ndB (by
    rw [s.lenB]; exact s.large)
  have asked := rest a ha (by simpa using other)
  have all : s.g :: (s.B ++ s.O) ⊆ Q := by
    intro i h
    rcases List.mem_cons.mp h with rfl | h
    · exact g
    rcases List.mem_append.mp h with h | h
    · by_cases ib : i = b
      · rw [ib]; exact r.first a ha asked
      exact rest i h ib
    exact r.last seen h
  have nd : (s.g :: (s.B ++ s.O)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨s.ndB,s.ndO,?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact s.bg h rfl
      exact s.tg (s.in_tail.mpr (.inl h)) rfl
    · rintro i hi j hj rfl
      exact s.tb (s.in_tail.mpr (.inl hj)) hi
  have bound := nd.length_le_of_subset all
  rw [List.length_cons,List.length_append,s.lenB] at bound
  unfold depth
  omega

#print axioms reserve
#print axioms advance
#print axioms play
#print axioms gate_required
#print axioms tree_lower

end Transfers.Gap.Board
