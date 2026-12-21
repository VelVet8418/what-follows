import GatesForce
import GatesCells

/-!
# Reserving the active gate and the active two-unit column
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {g k : Fin m} {q : List (Fin m)}

def Last (X q : List (Fin m)) (j : Fin m) := j ∈ X ∧ (j ∈ q → X ⊆ q)

theorem reserve (some : ∃ i, i ∈ X) (q : List (Fin m)) : ∃ i, Last X q i := by
  by_cases missed : ∃ i ∈ X, i ∉ q
  · obtain ⟨i,h,miss⟩ := missed
    exact ⟨i,h,fun e => False.elim (miss e)⟩
  obtain ⟨i,h⟩ := some
  exact ⟨i,h,fun _ {j} hj => Decidable.byContradiction fun e => missed ⟨j,hj,e⟩⟩

theorem Last.step (r : Last X q j) (inc : q ⊆ Q) :
    ∃ k, Last X Q k ∧ (j = k ∨ j ∉ q ∧ k ∉ q) := by
  by_cases all : X ⊆ Q
  · exact ⟨j,⟨r.1,fun _ => all⟩,.inl rfl⟩
  obtain ⟨k,t⟩ := reserve ⟨j,r.1⟩ Q
  exact ⟨k,t,.inr ⟨fun h => all fun _ ht => inc (r.2 h ht),fun h => all (t.2 (inc h))⟩⟩

theorem advance (u : Last s.G q g) (v : Last s.O q j) (inc : q ⊆ Q) :
    ∃ h k, Last s.G Q h ∧ Last s.O Q k ∧ Agree q (s.rowB g j) (s.rowB h k) := by
  obtain ⟨h,gh,one⟩ := u.step inc
  obtain ⟨k,ok,two⟩ := v.step inc
  have a : Agree q (s.rowB g j) (s.rowB h j) := by
    rcases one with rfl | ⟨a,b⟩
    · exact fun _ _ => rfl
    exact swapG a b
  have b : Agree q (s.rowB h j) (s.rowB h k) := by
    rcases two with rfl | ⟨a,b⟩
    · exact fun _ _ => rfl
    exact swapO a b
  exact ⟨h,k,gh,ok,fun i hi => (a _ hi).trans (b _ hi)⟩

theorem play (t : Tree m) (u : Last s.G q g) (v : Last s.O q j) :
    ∃ h k, Last s.G (q ++ t.path (s.rowB h k)) h ∧
      Last s.O (q ++ t.path (s.rowB h k)) k ∧ Agree q (s.rowB g j) (s.rowB h k) := by
  induction t generalizing q g j with
  | leaf answer =>
    exact ⟨g,j,by simpa [Tree.path] using u,by simpa [Tree.path] using v,fun _ _ => rfl⟩
  | ask i next ih =>
    have inc : q ⊆ q ++ [i] := fun _ h => List.mem_append.mpr (.inl h)
    obtain ⟨a,b,ga,ob,same⟩ := advance u v inc
    obtain ⟨h,k,gh,ok,eq⟩ := ih (s.rowB a b i) ga ob
    have hi := eq i (by simp)
    refine ⟨h,k,?_,?_,fun z hz => (same z hz).trans (eq z (inc hz))⟩
    · rw [Tree.path,← hi]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using gh
    rw [Tree.path,← hi]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ok

private theorem path_equal (t : Tree m) (x y : Row m) (same : Agree (t.path x) x y) :
    t.eval x = t.eval y := by
  induction t with
  | leaf answer => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval,Tree.eval,← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem i hk))

theorem tree_lower {d : Nat} (ok : AdaptiveAtMost s.c s.R s.answer d) : s.depth ≤ d := by
  obtain ⟨t,solve,costed⟩ := ok
  obtain ⟨a,u⟩ := reserve s.someG []
  obtain ⟨b,v⟩ := reserve s.someO []
  obtain ⟨g,j,rg,rj,_⟩ := play t u v
  let x := s.rowB g j
  let Q := t.path x
  change Last s.G Q g at rg
  change Last s.O Q j at rj
  have good := goodB rg.1 rj.1
  have len : Q.length ≤ d := costed x good.ok
  apply Nat.le_of_not_gt
  intro short
  have cert : s.Forces x Q := by
    intro y hy same
    change s.answer y = true
    rw [← solve _ hy,← path_equal t x y same,solve x good.ok]
    exact good.yes
  have must (i) (h : 2 ≤ s.rowB g j i) : i ∈ Q :=
    good.shallow cert (Nat.lt_of_le_of_lt len short) h
  have P : s.side ⊆ Q := side_sub
    (fun i hi => must i (by rw [atB hi]; omega))
    (rg.2 (must g (by rw [atG rg.1]; decide)))
  have O := rj.2 (must j (by rw [atO rj.1]; decide))
  have nd := paired s.ndP s.ndO (fun _ hp h => s.tp (s.in_tail.mpr (.inl h)) hp)
  have sub : s.side ++ s.O ⊆ Q := List.append_subset.mpr ⟨P,O⟩
  have := nd.length_le_of_subset sub
  rw [List.length_append,s.lenP] at this
  unfold depth at short
  omega

#print axioms advance
#print axioms play
#print axioms tree_lower

end Transfers.Gates.Board
