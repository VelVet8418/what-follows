import GatesBranch

/-!
# Case A. All of A or all of the tail in the first list
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {q : List (Fin m)} {a b g h k l : Fin m}

/-- A type IV input imitates a type III reply when exactly one
gate was asked and the selected two-unit column was missed. -/
theorem copyD (hg : g ∈ s.G) (hh : h ∈ s.G) (ne : h ≠ g)
    (mh : h ∉ q) (mj : j ∉ q) : Agree q (s.rowD h) (s.rowB g j) := by
  intro i hi
  have ei : i ≠ h := fun e => mh (e ▸ hi)
  have ej : i ≠ j := fun e => mj (e ▸ hi)
  have iff : i ∈ s.side ↔ i = g ∨ i ∈ s.B := by
    rw [s.in_side,gate_pair hg hh ne]
    simp [ei,or_comm]
  simp [rowD,rowB,trim,iff,ei,ej]

theorem Branch.with_gate (r : s.Branch q Q (s.rowB g j))
    (hg : g ∈ s.G) (hj : j ∈ s.O) (asked : g ∈ q) (hole : j ∉ q) :
    s.side ⊆ Q ∧ s.O ⊆ Q := by
  have need (k) (hk : k ∈ s.O) (mk : k ∉ q) :=
    needB hg hk (r.seen (goodB hg hk) (swapO mk hole) (r.inc asked)
      (by rw [atG hg]; decide))
  have B := (need j hj hole).1
  refine ⟨side_sub B ?_,?_⟩
  · intro h hh
    by_cases seen : h ∈ q
    · exact r.inc seen
    have ne : h ≠ g := fun e => seen (e.symm ▸ asked)
    have gp := s.in_side.mpr (.inr hg)
    have hp := s.in_side.mpr (.inr hh)
    have forced := r.seen (goodD hh) (copyD hg hh ne seen hole) (r.inc asked)
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigD gp))
    exact forced _ (bigD hp)
  intro k hk
  by_cases seen : k ∈ q
  · exact r.inc seen
  exact (need k hk seen).2.2

theorem Branch.no_gate (r : s.Branch q Q (s.rowB g j)) (hg : g ∈ s.G)
    (hj : j ∈ s.O) (hole : j ∉ q) (skip : ∀ k ∈ s.G, k ∉ q) :
    s.side ⊆ Q ∧ s.O ⊆ Q := by
  obtain ⟨b,hb⟩ := s.someB
  have all (h) (hh : h ∈ s.G) (k) (_ : k ∈ s.O) (mk : k ∉ q) :
      Agree q (s.rowB h k) (s.rowB g j) := by
    intro i hi
    exact (swapG (s := s) (j := k) (skip h hh) (skip g hg) i hi).trans
      (swapO mk hole i hi)
  have need (h) (hh : h ∈ s.G) (k) (hk : k ∈ s.O) (mk : k ∉ q) :
      s.B ⊆ Q ∧ h ∈ Q ∧ k ∈ Q := by
    obtain ⟨l,hl,ne⟩ := remaining hh s.ndG (Nat.le_of_eq s.lenG.symm)
    have p := goodB hh hk
    have t := goodB hl hk
    exact needB hh hk (r.pair (i := b) p t (all h hh k hk mk) (all l hl k hk mk)
      (by rw [atB hb]; omega) (by rw [atB hb]; omega)
      (by rw [atG hh]; decide) (zeroG hh hk ne.symm))
  refine ⟨side_sub (need g hg j hj hole).1 (fun i hi => (need i hi j hj hole).2.1),?_⟩
  intro k hk
  by_cases seen : k ∈ q
  · exact r.inc seen
  exact (need g hg k hk seen).2.2

theorem Short.force_side (small : s.Short q) :
    ∃ Q x, s.Branch q Q x ∧ s.side ⊆ Q ∧ s.O ⊆ Q := by
  by_cases all : s.O ⊆ q
  · obtain ⟨g,rg⟩ := reserve s.someG q
    obtain ⟨j,hj⟩ := s.someO
    have pass := goodB rg.1 hj
    obtain ⟨Q,r⟩ := small _ pass
    have need (h) (hh : h ∈ s.G) (same : Agree q (s.rowB h j) (s.rowB g j)) :=
      needB hh hj (r.seen (goodB hh hj) same (r.inc (all hj)) (by rw [atO hj]; decide))
    have B := (need g rg.1 (fun _ _ => rfl)).1
    refine ⟨Q,_,r,side_sub B ?_,fun _ h => r.inc (all h)⟩
    intro k hk
    by_cases seen : k ∈ q
    · exact r.inc seen
    exact (need k hk (swapG seen (fun h => seen (rg.2 h hk)))).2.1
  obtain ⟨j,hj,hole⟩ := not_all all
  by_cases seen : ∃ h ∈ s.G, h ∈ q
  · obtain ⟨g,hg,ask⟩ := seen
    obtain ⟨Q,r⟩ := small _ (goodB hg hj)
    exact ⟨Q,_,r,r.with_gate hg hj ask hole⟩
  obtain ⟨g,hg⟩ := s.someG
  obtain ⟨Q,r⟩ := small _ (goodB hg hj)
  exact ⟨Q,_,r,r.no_gate hg hj hole (fun k hk hit => seen ⟨k,hk,hit⟩)⟩

theorem Short.whole (small : s.Short q) (seen : s.A ⊆ q ∨ s.tail ⊆ q) : False := by
  obtain ⟨_,_,r,p,o⟩ := small.force_side
  rcases seen with a | t
  · exact r.over (fun _ h => r.inc (a h)) p o
  exact r.too_many p (fun _ h => r.inc (t h))

#print axioms copyD
#print axioms Branch.with_gate
#print axioms Branch.no_gate
#print axioms Short.whole

end Transfers.Gates.Board
