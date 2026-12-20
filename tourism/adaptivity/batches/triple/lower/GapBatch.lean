import GapReserve

/-!
# A single follow-up list cannot shorten the fixed prefix

Whenever q is the first list, one combined list Q must work on all
passing inputs giving the same replies to q. We force Q to cover the
entire active prefix. Repetitions can only increase its length.
-/
namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {q Q : List (Fin m)} {x : Row m}

def ShortBranch (s : Board m) (q : List (Fin m)) (x : Row m) :=
  ∃ Q, q ⊆ Q ∧ Q.length < s.cost ∧
    ∀ y, s.OK y → s.Yes y → Agree q y x → s.Forces y Q

private theorem over (short : Q.length < s.cost) (ha : s.A ⊆ Q) (hb : s.B ⊆ Q)
    (g : s.g ∈ Q) (ho : s.O ⊆ Q) : False := by
  have sub : s.active ⊆ Q := by
    intro k hk
    rcases List.mem_append.mp hk with hc | h
    · rcases s.in_core.mp hc with h | h | h
      · exact hb h
      · exact ha h
      rw [h]; exact g
    exact ho h
  have := s.ndActive.length_le_of_subset sub
  rw [s.lenActive] at this
  omega

/-- Once A and O have been covered, a short transcript has missed a unit column. -/
private theorem spare (short : Q.length < s.cost) (ha : s.A ⊆ Q) (ho : s.O ⊆ Q) :
    ∃ j ∈ s.L, j ∉ Q := by
  have nd : (s.A ++ s.tail).Nodup := by
    refine List.nodup_append.mpr ⟨s.ndA,s.ndT,?_⟩
    rintro i hi j hj rfl
    exact s.ta hj hi
  obtain ⟨j,hj,miss⟩ := untouched (Q := Q) nd (by
    rw [List.length_append,s.lenA,tail,List.length_append]
    have := s.lenL
    unfold cost at short
    omega)
  have ht := (List.mem_append.mp hj).resolve_left (fun h => miss (ha h))
  exact ⟨j,(s.in_tail.mp ht).resolve_left (fun h => miss (ho h)),miss⟩

/-- With A in the first list, vary the omitted member of B and the active
member of O while preserving the transcript. -/
theorem seen_A (all : s.A ⊆ q)
    (short : ∀ x, s.OK x → s.ShortBranch q x) : False := by
  obtain ⟨b,j,r⟩ := s.reserve q
  obtain ⟨ok,yes⟩ := second_pattern r.hb r.hj
  obtain ⟨Q,inc,size,cert⟩ := short _ ok
  have base := cert _ ok yes (fun _ _ => rfl)
  obtain ⟨g,_,rest⟩ := gate_required r.hb r.hj size base
  refine over size (fun _ h => inc (all h)) ?_ g ?_
  · intro i hi
    by_cases ne : i ≠ b
    · exact rest i hi ne
    have eq := Decidable.not_not.mp ne
    subst i
    by_cases seen : b ∈ q
    · exact inc seen
    obtain ⟨a,ha,diff⟩ := untouched (Q := [b]) s.ndB (by rw [s.lenB]; exact s.large)
    have hidden : a ∉ q := fun h => seen (r.first a ha h)
    obtain ⟨ok',yes'⟩ := second_pattern ha r.hj
    have forced := cert _ ok' yes' (swapB hidden seen)
    exact (gate_required ha r.hj size forced).2.2 b r.hb (Ne.symm (by simpa using diff))
  · intro k hk
    by_cases seen : k ∈ q
    · exact inc seen
    have hidden : j ∉ q := fun h => seen (r.last h hk)
    obtain ⟨ok',yes'⟩ := second_pattern r.hb hk
    have forced := cert _ ok' yes' (swapO seen hidden)
    exact (gate_required r.hb hk size forced).2.1

private theorem common_A {a : Fin m} (miss : a ∉ q) :
    ∃ j ∈ s.tail, ∀ k ∈ s.tail, k ∉ q → Agree q (s.rowA a k) (s.rowA a j) := by
  by_cases spare : ∃ j ∈ s.tail, j ∉ q
  · obtain ⟨j,hj,hole⟩ := spare
    refine ⟨j,hj,?_⟩
    intro k _ hidden i hi
    have ia : i ≠ a := fun e => miss (e ▸ hi)
    have ij : i ≠ j := fun e => hole (e ▸ hi)
    have ik : i ≠ k := fun e => hidden (e ▸ hi)
    simp [rowA,ia,ij,ik]
  obtain ⟨j,hj⟩ := s.someL
  exact ⟨j,s.in_tail.mpr (.inr hj),fun k hk hole => False.elim (spare ⟨k,hk,hole⟩)⟩

/-- When a is hidden in A, put a possible unit deficit there. Every still
unseen outside column can then carry the third part of the assignment. -/
theorem missed_A {a : Fin m} (ha : a ∈ s.A) (miss : a ∉ q)
    (short : ∀ x, s.OK x → s.ShortBranch q x) : False := by
  obtain ⟨j,hj,common⟩ := common_A (s := s) miss
  obtain ⟨ok,yes,big,_⟩ := first_pattern ha hj
  obtain ⟨Q,inc,size,cert⟩ := short _ ok
  have base := cert _ ok yes (fun _ _ => rfl)
  have A : s.A ⊆ Q := fun {i} h => required ok yes size base (big i h)
  have O : s.O ⊆ Q := by
    intro k hk
    by_cases seen : k ∈ q
    · exact inc seen
    have out := s.in_tail.mpr (.inl hk)
    obtain ⟨ok',yes',_,tip⟩ := first_pattern ha out
    exact required ok' yes' size (cert _ ok' yes' (common k out seen))
      (by rw [tip,s.co _ hk]; decide)
  obtain ⟨l,hl,hole⟩ := spare size A O
  have out := s.in_tail.mpr (.inr hl)
  obtain ⟨ok',yes',_⟩ := first_pattern ha out
  have forced := cert _ ok' yes' (common l out (fun h => hole (inc h)))
  apply over size A _ _ O
  · exact fun {i} h => require_core ha hl hole forced (s.in_core.mpr (.inl h))
      (fun h' => s.ab h' h)
  · exact require_core ha hl hole forced (s.in_core.mpr (.inr (.inr rfl)))
      (fun h => s.ag h rfl)

theorem batch_lower {n : Nat} (ok : TwoBatchAtMost s.c s.R s.answer n) : s.cost ≤ n := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨q,branches⟩ := two_batch_iff.mp ok
  have short (x) (hx : s.OK x) : s.ShortBranch q x := by
    obtain ⟨u,len,good⟩ := branches x hx
    refine ⟨q ++ u,fun _ h => List.mem_append.mpr (.inl h),by rw [List.length_append]; omega,?_⟩
    intro y hy yes first z hz same
    have same' : Agree q z x := by
      intro i h
      exact (same i (List.mem_append.mpr (.inl h))).symm.trans (first i h)
    have eq := good y z hy hz first same' (fun i h => same i (List.mem_append.mpr (.inr h)))
    exact eq.symm.trans yes
  by_cases all : s.A ⊆ q
  · exact seen_A all short
  have hole : ∃ i ∈ s.A, i ∉ q := by
    apply Classical.byContradiction
    intro none
    exact all (fun {i} hi => Decidable.byContradiction fun h => none ⟨i,hi,h⟩)
  obtain ⟨a,ha,miss⟩ := hole
  exact missed_A ha miss short

#print axioms seen_A
#print axioms missed_A
#print axioms batch_lower

end Transfers.Gap.Board
