import RoundModel
import BatchFrame

/-!
# A finite representation for any number of batches

Keep a complete table for just the positive label. In each column
retain equality, the successor relation, and which entries are at
the two capacity bounds. This information determines every budget
for every number of rounds, even across slices of different totals.

No condition on the Boolean function, the rank or the number of
negative rows is used.
-/
namespace Transfers.Rounds.PositiveTable

variable {m : Nat} {ι : Type}

structure Table (m : Nat) (ι : Type) where
  c : Row m
  R : Nat
  f : Row m → Bool
  row : ι → Row m
  sound : ∀ a, Feasible c R (row a) ∧ f (row a) = true
  complete : ∀ x, Feasible c R x → f x = true → ∃ a, row a = x

namespace Table

def fiber (s : Table m ι) (q : List (Fin m)) (v : List Nat) (x : Row m) :=
  Feasible s.c s.R x ∧ q.map x = v

def exitAt (s : Table m ι) (a : ι) (i j : Fin m) :=
  i ≠ j ∧ 0 < s.row a i ∧ s.row a j < s.c j ∧
    ∀ b, ¬Transfer i j (s.row a) (s.row b)

variable {s t : Table m ι} {q : List (Fin m)} {v w : List Nat}

private theorem side {x y : Row m} {i j : Fin m}
    (hx : Feasible s.c s.R x) (hy : Feasible s.c s.R y)
    (ok : s.f x = true) (no : s.f y = false)
    (step : Transfer i j x y) (h : q.map x = v) :
    ∃ a, q.map (s.row a) = v ∧ s.exitAt a i j := by
  obtain ⟨a,rfl⟩ := s.complete x hx ok
  refine ⟨a,h,step.distinct,by have := step.loss; omega,
    by have := step.gain; have := hy.1 j; omega,?_⟩
  intro b tr
  have eq : y = s.row b := by
    funext k
    by_cases hi : k = i
    · subst k
      exact Nat.add_right_cancel (step.loss.symm.trans tr.loss)
    by_cases hj : k = j
    · subst k
      exact step.gain.trans tr.gain.symm
    exact (step.off k hi hj).symm.trans (tr.off k hi hj)
  rw [eq,(s.sound b).2] at no
  contradiction

theorem mixed :
    ¬Same (s.fiber q v) s.f ↔
    ∃ a i j, q.map (s.row a) = v ∧ i ∉ q ∧ j ∉ q ∧ s.exitAt a i j := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro missing
    apply bad
    intro x y hx hy
    by_cases eq : s.f x = s.f y
    · exact eq
    have same : Agree q x y := answers_eq_iff.mp (hx.2.trans hy.2.symm)
    obtain ⟨i,j,mi,mj,u,z,hu,hz,au,az,tr,change⟩ := local_flip hx.1 hy.1 same eq
    have pu : q.map u = v := (answers_eq_iff.mpr au).trans hy.2
    have pz : q.map z = v := (answers_eq_iff.mpr az).trans hy.2
    cases h : s.f u
    · have k : s.f z = true := by cases k : s.f z <;> simp_all only [ne_eq,not_true_eq_false]
      have rev : Transfer j i z u :=
        ⟨tr.distinct.symm,tr.gain,tr.loss,fun l lj li => (tr.off l li lj).symm⟩
      obtain ⟨a,ha,ea⟩ := side hz hu k h rev pz
      exact False.elim (missing ⟨a,j,i,ha,mj,mi,ea⟩)
    · have k : s.f z = false := by cases k : s.f z <;> simp_all only [ne_eq,not_true_eq_false]
      obtain ⟨a,ha,ea⟩ := side hu hz h k tr pu
      exact False.elim (missing ⟨a,i,j,ha,mi,mj,ea⟩)
  rintro ⟨a,i,j,ha,mi,mj,ij,donor,room,leave⟩ constant
  obtain ⟨y,hy,tr⟩ := Batch.move_unit (s.sound a).1 ij donor room
  have py := answers_eq_iff.mpr (Batch.transfer_agree tr mi mj)
  have yes := (constant _ _ ⟨(s.sound a).1,ha⟩ ⟨hy,py.symm.trans ha⟩).symm.trans (s.sound a).2
  obtain ⟨b,rfl⟩ := s.complete _ hy yes
  exact leave b tr

structure Matches (s t : Table m ι) : Prop where
  equal : ∀ a b i, s.row a i = s.row b i ↔ t.row a i = t.row b i
  next : ∀ a b i, s.row a i = s.row b i + 1 ↔ t.row a i = t.row b i + 1
  positive : ∀ a i, 0 < s.row a i ↔ 0 < t.row a i
  room : ∀ a i, s.row a i < s.c i ↔ t.row a i < t.c i

namespace Matches

theorem symm (h : s.Matches t) : t.Matches s :=
  ⟨fun a b i => (h.equal a b i).symm,fun a b i => (h.next a b i).symm,
    fun a i => (h.positive a i).symm,fun a i => (h.room a i).symm⟩

theorem step (h : s.Matches t) {i j : Fin m} {a b : ι}
    (tr : Transfer i j (s.row a) (s.row b)) : Transfer i j (t.row a) (t.row b) :=
  ⟨tr.distinct,(h.next _ _ _).mp tr.loss,(h.next _ _ _).mp tr.gain,
    fun k ki kj => (h.equal _ _ _).mp (tr.off k ki kj)⟩

theorem exit (h : s.Matches t) {i j : Fin m} {a : ι}
    (ex : s.exitAt a i j) : t.exitAt a i j :=
  ⟨ex.1,(h.positive _ _).mp ex.2.1,(h.room _ _).mp ex.2.2.1,
    fun b tr => ex.2.2.2 b (h.symm.step tr)⟩

private theorem split_reply {a b c d : List Nat} (size : a.length = b.length) :
    a ++ c = b ++ d ↔ a = b ∧ c = d := by
  refine ⟨fun eq => List.append_inj eq size,?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

private theorem append_fiber (s : Table m ι) (q r : List (Fin m)) (v z : List Nat)
    (len : q.length = v.length) :
    after (s.fiber q v) r z = s.fiber (q++r) (v++z) := by
  funext x
  apply propext
  simp only [after,fiber,List.map_append,and_assoc]
  have size : (q.map x).length = v.length := by simpa only [List.length_map] using len
  rw [split_reply size]

theorem transport (h : s.Matches t) {r d : Nat}
    (len : q.length = v.length) (width : q.length = w.length)
    (rel : ∀ a, q.map (s.row a) = v ↔ q.map (t.row a) = w)
    (ok : Can r (s.fiber q v) s.f d) : Can r (t.fiber q w) t.f d := by
  induction r generalizing q d v w with
  | zero =>
    change Same (t.fiber q w) t.f
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,i,j,ha,mi,mj,ex⟩ := mixed.mp bad
    exact (mixed.mpr ⟨a,i,j,(rel a).mpr ha,mi,mj,h.symm.exit ex⟩) ok
  | succ r ih =>
    obtain ⟨b,size,run⟩ := ok
    refine ⟨b,size,fun reply => ?_⟩
    by_cases existsRow : ∃ a, b.map (t.row a) = reply
    · obtain ⟨a,rfl⟩ := existsRow
      have go := run (b.map (s.row a))
      rw [append_fiber _ _ _ _ _ len] at go
      rw [append_fiber _ _ _ _ _ width]
      refine ih (by simp [len]) (by simp [width]) ?_ go
      intro z
      have eq : b.map (s.row z) = b.map (s.row a) ↔ b.map (t.row z) = b.map (t.row a) := by
        rw [answers_eq_iff,answers_eq_iff]
        exact ⟨fun u k hk => (h.equal _ _ _).mp (u k hk),
          fun u k hk => (h.equal _ _ _).mpr (u k hk)⟩
      simp only [List.map_append]
      rw [split_reply (by simpa only [List.length_map] using len),
          split_reply (by simpa only [List.length_map] using width),eq,rel]
    have no (x) (hx : after (t.fiber q w) b reply x) : t.f x = false := by
      cases e : t.f x
      · rfl
      obtain ⟨a,rfl⟩ := t.complete _ hx.1.1 e
      exact False.elim (existsRow ⟨a,hx.2⟩)
    exact Same.can (fun x y hx hy => (no x hx).trans (no y hy).symm)

private theorem root (s : Table m ι) : s.fiber [] [] = Feasible s.c s.R := by
  funext x
  simp [fiber]

theorem budgets (h : s.Matches t) (r d : Nat) :
    AtMost s.c s.R s.f r d ↔ AtMost t.c t.R t.f r d := by
  unfold AtMost
  rw [← root s,← root t]
  exact ⟨h.transport rfl rfl (fun _ => Iff.rfl),h.symm.transport rfl rfl (fun _ => Iff.rfl)⟩

theorem costs (h : s.Matches t) (r d : Nat) :
    MinimumCost s.c s.R s.f r d ↔ MinimumCost t.c t.R t.f r d := by
  simp only [MinimumCost, h.budgets]

#print axioms budgets
#print axioms costs
end Matches
end Table
end Transfers.Rounds.PositiveTable
