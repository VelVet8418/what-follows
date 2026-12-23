import TotalBudget

/-!
# No slack and an ordinary position holding R-1

Read Y and every ordinary position that could hold R-1. When exactly
one unit remains, test the smaller of the two possible classes of
places for it. In all other cases finish the ordinary positions of
capacity at least two.
-/
namespace Transfers.ExactTotal.Core

variable {m : Nat} {g : Game m} (d : Core g) {x : Row m} {i j : Fin m}

def large := d.Y ++ d.tail (g.R - 1)

def free := (List.finRange m).filter fun i => decide (i ∉ d.C ∧ i ∉ d.large)

theorem free_mem : i ∈ d.free ↔ i ∉ d.C ∧ i ∉ d.large := by simp [free]

theorem nf : d.free.Nodup := List.filter_sublist.nodup (List.nodup_finRange m)

theorem large_x (hi : i ∈ d.large) : i ∉ d.X := by
  intro inx
  rcases List.mem_append.mp hi with h | h
  · exact Nat.not_lt_of_ge (d.ymem.mp h).2 (d.xmem.mp inx).2
  exact (d.tail_mem.mp h).1 (d.xmem.mp inx).1

theorem no_x (zero : d.s = 0) (good : g.Good x) (hi : i ∈ d.X) : x i = 0 := by
  have le := d.bound good i
  rw [d.ux hi,zero] at le
  omega

private theorem unit_reply (high : 3 ≤ g.R) (zero : d.s = 0)
    (cap : g.R - 1 ≤ d.b)
    (r : g.Reply d.large x i (x i) 1) :
    g.Finish d.large x := by
  have pass (p) (hp : p ∈ d.large) (q) (hq : q ∈ d.free) :
      g.Good (pair p (x i) q 1) := by
    obtain ⟨out,miss⟩ := d.free_mem.mp hq
    have sum := r.sum
    apply d.accept (i := p) (j := q) (fun e => miss (e ▸ hp)) sum _ out (g.pos q)
    rcases List.mem_append.mp hp with hy | ht
    · have := d.low_y hy
      omega
    obtain ⟨ordinary,le⟩ := d.tail_mem.mp ht
    rw [d.ordinary ordinary]
    omega
  have fail (p) (hp : p ∈ d.large) (q) (hq : q ∈ d.X) :
      ¬g.Yes (pair p (x i) q 1) := by
    have ne : p ≠ q := fun e => d.large_x hp (e.symm ▸ hq)
    have fit : x i ≤ g.c p := by
      rcases List.mem_append.mp hp with hy | ht
      · have := d.low_y hy
        have := d.cap p
        have := r.sum
        omega
      have := (d.tail_mem.mp ht).2
      have := r.sum
      omega
    intro yes
    have ok := Game.pair_ok ne r.sum fit (g.pos q)
    have drop := d.no_x zero ⟨ok,yes⟩ hq
    rw [right ne] at drop
    contradiction
  have sub : g.choices d.large i (x i) 1 ⊆ d.free := by
    intro l hl
    obtain ⟨out,h⟩ := Game.mem_choices.mp hl
    refine d.free_mem.mpr ⟨?_,out⟩
    intro inside
    rcases d.split inside with h' | h'
    · exact fail i r.read l h' h.yes
    exact out (List.mem_append.mpr (.inl h'))
  have other : g.others d.large i (x i) 1 ⊆ d.X := by
    intro l hl
    obtain ⟨out,h⟩ := Game.mem_others.mp hl
    by_cases inside : l ∈ d.C
    · exact (d.split inside).resolve_right fun hy => out (List.mem_append.mpr (.inl hy))
    exact False.elim (h (pass i r.read l (d.free_mem.mpr ⟨inside,out⟩)))
  obtain ⟨j,hj⟩ := r.exists_choice
  have bound := Game.residual (d.nyt (g.R-1)) d.nf d.nx
    (fun _ h hf => (d.free_mem.mp hf).2 h) (fun _ h => d.large_x h)
    ⟨i,r.read⟩ ⟨j,sub hj⟩ (a := x i) (by have := r.sum; omega) pass fail
  change d.large.length + min d.free.length d.X.length ≤ g.D at bound
  by_cases le : d.free.length ≤ d.X.length
  · exact ⟨d.free,by omega,r.correct sub⟩
  exact ⟨d.X,by omega,r.complement rfl other⟩

theorem tight (high : 3 ≤ g.R) (zero : d.s = 0) (big : ∃ i, i ∈ d.tail (g.R - 1)) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  obtain ⟨z,hz⟩ := big
  obtain ⟨out,fit⟩ := d.tail_mem.mp hz
  have cap : g.R - 1 ≤ d.b := Nat.le_trans fit (d.low z out)
  let U := d.Y ++ d.tail 2
  have allow (i) (hi : i ∈ U) : 2 ≤ d.u i := by
    rcases List.mem_append.mp hi with hy | ht
    · have := d.low_y hy
      omega
    obtain ⟨o,f⟩ := d.tail_mem.mp ht
    rw [d.ordinary o]
    exact f
  have seen : z ∈ U := List.mem_append.mpr (.inr (d.tail_mem.mpr ⟨out,by omega⟩))
  have point : d.p ∈ U := List.mem_append.mpr (.inl d.point)
  have bound := (d.inside_cost (d.nyt 2) out seen point (a := g.R-2) (by omega)
    (Nat.le_refl 2) (by omega) (by omega) allow).1
  have sub : d.large ⊆ U := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact List.mem_append.mpr (.inl h)
    obtain ⟨o,f⟩ := d.tail_mem.mp h
    exact List.mem_append.mpr (.inr (d.tail_mem.mpr ⟨o,by omega⟩))
  obtain ⟨Q,_,mem,len,_⟩ := OrderedGap.complement (d.nyt 2) (d.nyt (g.R-1)) sub
  change Q.length + d.large.length = U.length at len
  change U.length ≤ g.D + 1 at bound
  have rank := g.rank
  have fits : d.large.length ≤ g.D + g.k/2 := by omega
  apply Game.plan d.large fits
  intro x good
  by_cases unit : ∃ i ∈ d.large, x i + 1 = g.R
  · obtain ⟨i,hi,sum⟩ := unit
    rcases Game.split_reply good fits hi (by omega) with done | ⟨b,r⟩
    · exact done
    have e : b = 1 := by have := r.sum; omega
    subst b
    exact d.unit_reply high zero cap r
  apply Game.hidden (Q := Q) high (by omega)
  · intro y hy _ j hj
    rw [List.mem_append,not_or] at hj
    have absent : j ∉ U := fun h => hj.2 ((mem j).mpr ⟨h,hj.1⟩)
    by_cases inside : j ∈ d.C
    · have inx := (d.split inside).resolve_right (fun h => absent (List.mem_append.mpr (.inl h)))
      rw [d.no_x zero hy inx]; decide
    have no : ¬ 2 ≤ g.c j := fun h => absent (List.mem_append.mpr
      (.inr (d.tail_mem.mpr ⟨inside,h⟩)))
    have := hy.ok.1 j
    omega
  intro y hy ay i hi sum _ _
  apply False.elim
  apply unit
  have seen : i ∈ d.large := by
    rcases List.mem_append.mp hi with h | h
    · exact h
    rcases List.mem_append.mp ((mem i).mp h).1 with h' | h'
    · exact List.mem_append.mpr (.inl h')
    have := hy.ok.1 i
    exact List.mem_append.mpr (.inr (d.tail_mem.mpr ⟨(d.tail_mem.mp h').1,by omega⟩))
  exact ⟨i,seen,by rw [← ay i seen]; exact sum⟩

#print axioms tight

end Transfers.ExactTotal.Core
