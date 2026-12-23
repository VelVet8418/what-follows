import TotalLists

/-!
# Which observations a certificate must contain

If at least three positions are unasked, a passing pair must expose
each value of at least two. A fixed list has to respect the same
condition across the entire family, even with just two unasked.
-/
namespace Transfers.ExactTotal.Family
variable {m : Nat} {f : Family m} {i j l : Fin m} {x : Row m}
  {Q : List (Fin m)} {n : Nat}

def Forces (f : Family m) (x : Row m) (Q : List (Fin m)) :=
  ∀ y, f.OK y → Agree Q x y → f.Yes y

theorem hit (ok : f.OK x) (cert : f.Forces x Q)
    (ne : i ≠ j) (hi : 2 ≤ x i) (hj : 0 < x j)
    (zero : x l = 0) (miss : l ∉ Q) : i ∈ Q := by
  apply Decidable.byContradiction
  intro hole
  have il : i ≠ l := by intro e; rw [e] at hi; omega
  have jl : j ≠ l := by intro e; rw [e] at hj; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit ok il (by omega) (by rw [zero]; exact (f.caps l).1)
  have yes := cert y hy (Batch.transfer_agree tr hole miss)
  obtain ⟨p,q,_,pq,sum,_⟩ := shape hy yes
  have support (u) (pos : 0 < y u) : u ∈ [p,q] := by
    apply Decidable.byContradiction
    intro out
    have zero := Gap.outside_zero (U := [p,q]) (x := y) (by simp [pq])
      (by simp [sum,hy.2]) out
    omega
  have sub : [i,j,l] ⊆ [p,q] := by
    have := tr.loss
    have := tr.gain
    have := tr.off j ne.symm jl
    intro u hu
    apply support
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  have nd : [i,j,l].Nodup := by simp [ne,il,jl]
  have impossible := nd.length_le_of_subset sub
  simp at impossible

theorem required (ok : f.OK x) (cert : f.Forces x Q) (short : Q.length + 3 ≤ m)
    (ne : i ≠ j) (hi : 2 ≤ x i) (hj : 0 < x j) (sum : x i + x j = 8) : i ∈ Q := by
  obtain ⟨l,_,miss⟩ := untouched (Q := i :: j :: Q) (List.nodup_finRange m) (by
    simp only [List.length_cons,List.length_finRange]; omega)
  simp only [List.mem_cons,not_or] at miss
  have eq := congrFun (unique_pair (x := x) ne (by rw [ok.2,sum]; omega)) l
  rw [off miss.1 miss.2.1] at eq
  exact hit ok cert ne hi hj eq miss.2.2

theorem main_ne (f : Family m) (hj : j ∈ f.M) : f.b ≠ j :=
  fun eq => f.high_middle f.hb (eq.symm ▸ hj)

theorem alt_ne (f : Family m) (hi : i ∈ f.A) (hj : j ∈ f.T) : i ≠ j :=
  fun eq => f.high_tail (f.ha hi) (eq.symm ▸ hj)

def alt (f : Family m) (i j : Fin m) := pair i (8-f.c j) j (f.c j)

theorem alt_good (f : Family m) (hi : i ∈ f.A) (hj : j ∈ f.T) :
    f.OK (f.alt i j) ∧ f.Yes (f.alt i j) := by
  have := f.small hj
  exact f.good_pair (f.ha hi) hj (by omega) (by rw [f.ca _ hi]; omega) (Nat.le_refl _)

theorem main_hit (hj : j ∈ f.M) (cert : f.Forces (pair f.b 6 j 2) Q)
    (short : Q.length + 3 ≤ m) : f.b ∈ Q ∧ j ∈ Q := by
  have ne := f.main_ne hj
  have ok := (f.main_pair hj).1
  constructor
  · exact required ok cert short ne (by rw [left]; decide) (by rw [right ne]; decide)
      (by rw [left,right ne])
  exact required ok cert short ne.symm (by rw [right ne]; decide) (by rw [left]; decide)
    (by rw [left,right ne])

theorem alt_hit (hi : i ∈ f.A) (hj : j ∈ f.T) (cert : f.Forces (f.alt i j) Q)
    (short : Q.length + 3 ≤ m) : i ∈ Q ∧ (j ∈ f.O → j ∈ Q) := by
  have ne := f.alt_ne hi hj
  have ok := (f.alt_good hi hj).1
  have := f.small hj
  have a : f.alt i j i = 8-f.c j := left
  have b : f.alt i j j = f.c j := right ne
  refine ⟨required ok cert short ne (by omega) (by omega) (by omega),?_⟩
  intro h
  have := f.co _ h
  exact required ok cert short ne.symm (by omega) (by omega) (by omega)

theorem all_active (h : f.H ⊆ Q) (u : f.M ⊆ Q) : f.cost ≤ Q.length := by
  have sub : f.active ⊆ Q := by
    rw [active,C,List.append_assoc]
    exact fun _ e => (List.mem_append.mp e).elim (fun a => h a) (fun a => u a)
  rw [← f.lenA]
  exact f.nactive.length_le_of_subset sub

theorem fixed_lower (works : Sufficient f.c 8 f.vote Q) : f.cost ≤ Q.length := by
  apply Nat.le_of_not_gt
  intro short
  have force (x) (pass : f.OK x ∧ f.Yes x) : f.Forces x Q := by
    intro y ok same
    exact (works x y pass.1 ok same).symm.trans pass.2
  have spare (i : Fin m) : ∃ l, l ≠ i ∧ l ∉ Q := by
    have := f.total_columns
    have := f.lengthL
    obtain ⟨l,_,miss⟩ := untouched (Q := i :: Q) (List.nodup_finRange m)
      (by rw [List.length_cons,List.length_finRange]; omega)
    exact ⟨l,by simpa using miss⟩
  have base : f.b ∈ Q := by
    obtain ⟨l,lb,miss⟩ := spare f.b
    obtain ⟨j,hj,jl⟩ := untouched (Q := [l]) f.nm (by
      simp only [M,List.length_append,List.length_cons,List.length_nil]
      have := f.someA
      have := f.lengthZ
      have := f.lengthO
      omega)
    have lj : l ≠ j := Ne.symm (by simpa using jl)
    have ne := f.main_ne hj
    exact hit (f.main_pair hj).1 (force _ (f.main_pair hj)) ne
      (by rw [left]; decide) (by rw [right ne]; decide) (off lb lj) miss
  have mid : f.M ⊆ Q := by
    intro j hj
    obtain ⟨l,lj,miss⟩ := spare j
    have ne := f.main_ne hj
    have lb : l ≠ f.b := fun eq => miss (eq.symm ▸ base)
    exact hit (f.main_pair hj).1 (force _ (f.main_pair hj)) ne.symm
      (by rw [right ne]; decide) (by rw [left]; decide) (off lb lj) miss
  have high : f.H ⊆ Q := by
    intro i hi
    rcases f.inH.mp hi with ha | e
    · obtain ⟨o,ho⟩ := f.o_pos
      obtain ⟨l,li,miss⟩ := spare i
      have seen := mid (f.inM.mpr (.inr ho))
      have lo : l ≠ o := fun eq => miss (eq.symm ▸ seen)
      have ne := f.alt_ne ha (f.ot ho)
      have pass := f.alt_good ha (f.ot ho)
      exact hit pass.1 (force _ pass) ne (by rw [alt,left,f.co _ ho]; decide)
        (by rw [alt,right ne,f.co _ ho]; decide) (off li lo) miss
    rw [e]; exact base
  exact Nat.not_le_of_gt short (all_active high mid)

theorem tree_lower (ok : AdaptiveAtMost f.c 8 f.vote n) : f.depth ≤ n := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨t,solves,within⟩ := ok
  obtain ⟨o,ho⟩ := f.o_pos
  obtain ⟨p,j,u,v⟩ := last_pair (E := [f.b]) (F := f.M) t 6 2
    ⟨f.b,by simp⟩ ⟨o,f.inM.mpr (.inr ho)⟩
  have pe : p = f.b := List.mem_singleton.mp u.1
  subst p
  obtain ⟨hx,yes⟩ := f.main_pair v.1
  have cert : f.Forces (pair f.b 6 j 2) (t.path (pair f.b 6 j 2)) := by
    intro y hy same
    change f.vote y = true
    rw [← solves y hy,← same_eval same,solves _ hx]
    exact yes
  have := within _ hx
  have := f.enough
  obtain ⟨seen,tip⟩ := main_hit v.1 cert (by omega)
  have lower := disjoint_length (E := [f.b]) (by simp) f.nm
    (by simpa using f.high_middle f.hb) (by simpa using seen) (v.2 tip)
  rw [List.length_cons,List.length_nil,M,List.length_append] at lower
  unfold depth at short
  omega

#print axioms main_hit
#print axioms alt_hit
#print axioms fixed_lower
#print axioms tree_lower

end Transfers.ExactTotal.Family
