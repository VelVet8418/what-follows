import RouteForce

/-!
# The sequential adversary

Put the two units at the last queried member of the middle block.
At each node the reserved position may be changed only if both
positions remain hidden. The final path is realized by a feasible row.
-/
namespace Transfers.OrderedGap.Board

variable {m : Nat} {d : Board m} {q P : List (Fin m)} {j : Fin m}

def Reserved (d : Board m) (q : List (Fin m)) (j : Fin m) :=
  j ∈ d.middle ∧ (j ∈ q → d.middle ⊆ q)

theorem reserve (d : Board m) (q : List (Fin m)) : ∃ j, d.Reserved q j := by
  by_cases h : ∃ j ∈ d.middle, j ∉ q
  · obtain ⟨j,hj,hole⟩ := h
    exact ⟨j,hj,fun seen => False.elim (hole seen)⟩
  obtain ⟨j,hj⟩ := d.someO
  exact ⟨j,List.mem_append.mpr (.inr hj),fun _ {i} hi =>
    Decidable.byContradiction fun hole => h ⟨i,hi,hole⟩⟩

theorem swap {k : Fin m} (h : j ∉ q) (h' : k ∉ q) :
    Agree q (d.mainRow P j) (d.mainRow P k) := by
  intro i hi
  have ne : i ≠ j := fun e => h (e ▸ hi)
  have ne' : i ≠ k := fun e => h' (e ▸ hi)
  simp [mainRow,ne,ne']

theorem play (t : Tree m) (r : d.Reserved q j) (P : List (Fin m)) :
    ∃ k, d.Reserved (q ++ t.path (d.mainRow P k)) k ∧
      Agree q (d.mainRow P j) (d.mainRow P k) := by
  induction t generalizing q j with
  | leaf answer => exact ⟨j,by simpa [Tree.path] using r,fun _ _ => rfl⟩
  | ask i next ih =>
    have inc : q ⊆ q ++ [i] := fun _ h => List.mem_append.mpr (.inl h)
    have step : ∃ k, d.Reserved (q ++ [i]) k ∧ Agree q (d.mainRow P j) (d.mainRow P k) := by
      by_cases all : d.middle ⊆ q ++ [i]
      · exact ⟨j,⟨r.1,fun _ => all⟩,fun _ _ => rfl⟩
      obtain ⟨k,u⟩ := d.reserve (q ++ [i])
      exact ⟨k,u,swap (fun h => all fun _ ht => inc (r.2 h ht)) (fun h => all (u.2 (inc h)))⟩
    obtain ⟨a,h,eq⟩ := step
    obtain ⟨k,last,same⟩ := ih (d.mainRow P a i) h
    have hi := same i (by simp)
    refine ⟨k,?_,?_⟩
    · rw [Tree.path,← hi]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using last
    · exact fun z hz => (eq z hz).trans (same z (inc hz))

private theorem path_equal (t : Tree m) (x y : Row m) (same : Agree (t.path x) x y) :
    t.eval x = t.eval y := by
  induction t with
  | leaf answer => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval,Tree.eval,← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem i hk))

theorem tree_lower {n : Nat} (r : d.Route P) (prim : d.Primary P)
    (ok : AdaptiveAtMost d.c d.R d.vote n) : d.depth ≤ n := by
  obtain ⟨t,solve,costed⟩ := ok
  obtain ⟨a,init⟩ := d.reserve []
  obtain ⟨j,last,_⟩ := play t init P
  let x := d.mainRow P j
  let Q := t.path x
  change d.Reserved Q j at last
  obtain ⟨hx,yes,big,tip⟩ := main_pattern r prim last.1
  have len : Q.length ≤ n := costed _ hx
  by_cases enough : d.cost ≤ Q.length
  · unfold depth cost at *
    have := d.budget
    omega
  have cert : d.Forces x Q := by
    intro y hy same
    change d.vote y = true
    rw [← solve _ hy,← path_equal t x y same,solve x hx]
    exact yes
  have force (i) (large : 2 ≤ d.mainRow P j i) : i ∈ Q :=
    required hx yes (Nat.lt_of_not_ge enough) cert large
  have all := last.2 (force j (by rw [tip]; omega))
  have sub : P ++ d.middle ⊆ Q := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact force i (big i h)
    exact all h
  have nd : (P ++ d.middle).Nodup := by
    refine List.nodup_append.mpr ⟨r.nd,d.ndM,?_⟩
    rintro i hi k hk rfl
    exact d.midH hk (r.sub hi)
  have := nd.length_le_of_subset sub
  rw [List.length_append,r.len,middle,List.length_append] at this
  unfold depth
  omega

#print axioms reserve
#print axioms play
#print axioms tree_lower

end Transfers.OrderedGap.Board
