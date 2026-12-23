import TotalReserve

/-!
# The first positive observation

A single positive observation reduces every passing completion to a
known pair with a known balance. Query the candidates for the balance.
When just one unit remains the complementary list also works.
-/
namespace Transfers.ExactTotal.Game

variable {m a b : Nat} {I Q : List (Fin m)} {x y z : Row m}
  {g : Game m} {i j : Fin m} {t : Tree m}

theorem one_left {c : Row m} {R : Nat} (ok : Feasible c R z) (sum : z i + 1 = R) :
    ∃ j, i ≠ j ∧ z j = 1 ∧ z = pair i (z i) j 1 := by
  have h : ∃ j, j ≠ i ∧ 0 < z j := by
    apply Classical.byContradiction
    intro no
    have eq := Batch.total_supported (x := z) (E := [i]) (by simp) (by
      intro j hj
      exact Nat.eq_zero_of_not_pos fun p => no ⟨j,by simpa using hj,p⟩)
    simp at eq
    have := ok.2
    omega
  obtain ⟨j,ne,pos⟩ := h
  have := pair_le z ne
  have := ok.2
  have unit : z j = 1 := by omega
  have eq := unique_pair (x := z) ne.symm (by omega)
  rw [unit] at eq
  exact ⟨j,ne.symm,unit,eq⟩

structure Reply (g : Game m) (I : List (Fin m)) (x : Row m) (i : Fin m) (a b : Nat) : Prop where
  good : g.Good x
  read : i ∈ I
  value : x i = a
  first : 0 < a
  rest : 0 < b
  sum : a + b = g.R
  zero : ∀ l ∈ I, l ≠ i → x l = 0

theorem split_reply (good : g.Good x) (fits : I.length ≤ g.D + g.k/2)
    (hi : i ∈ I) (pos : 0 < x i) :
    g.Finish I x ∨ ∃ b, g.Reply I x i (x i) b := by
  have := cell_le x i
  have := good.ok.2
  by_cases full : x i = g.R
  · exact .inl (close_one fits good hi full)
  by_cases more : ∃ j ∈ I, j ≠ i ∧ 0 < x j
  · obtain ⟨j,hj,ne,p⟩ := more
    exact .inl (close_two fits good hj hi ne (good.two ne p pos))
  exact .inr ⟨g.R - x i,good,hi,rfl,pos,by omega,by omega,
    fun j hj ne => Nat.eq_zero_of_not_pos fun p => more ⟨j,hj,ne,p⟩⟩

noncomputable def choices (g : Game m) (I : List (Fin m)) (i : Fin m) (a b : Nat) :=
  by classical exact (List.finRange m).filter fun j => decide (j ∉ I ∧ g.Good (pair i a j b))

noncomputable def others (g : Game m) (I : List (Fin m)) (i : Fin m) (a b : Nat) :=
  by classical exact (List.finRange m).filter fun j => decide (j ∉ I ∧ ¬g.Good (pair i a j b))

theorem mem_choices : j ∈ g.choices I i a b ↔ j ∉ I ∧ g.Good (pair i a j b) := by
  classical
  simp [choices]

theorem mem_others : j ∈ g.others I i a b ↔ j ∉ I ∧ ¬g.Good (pair i a j b) := by
  classical
  simp [others]

theorem choices_nd : (g.choices I i a b).Nodup := List.filter_sublist.nodup (List.nodup_finRange m)

theorem others_nd : (g.others I i a b).Nodup := List.filter_sublist.nodup (List.nodup_finRange m)

namespace Reply
variable (r : g.Reply I x i a b)
include r

theorem candidate (h : g.Good y) (same : Agree I y x) :
    ∃ j ∈ g.choices I i a b, i ≠ j ∧ y j = b ∧ y = pair i a j b := by
  have yi := (same i r.read).trans r.value
  have := r.first
  have := r.rest
  have := r.sum
  obtain ⟨j,ne,p,sum,eq⟩ := h.support (i := i) (by omega) (by omega)
  have yj : y j = b := by omega
  have miss : j ∉ I := by
    intro hj
    have := (same j hj).trans (r.zero j hj ne.symm)
    omega
  rw [yi,yj] at eq
  exact ⟨j,mem_choices.mpr ⟨miss,eq ▸ h⟩,ne,yj,eq⟩

theorem exists_choice : ∃ j, j ∈ g.choices I i a b := by
  obtain ⟨j,hj,_⟩ := r.candidate r.good (fun _ _ => rfl)
  exact ⟨j,hj⟩

theorem correct (sub : g.choices I i a b ⊆ Q) : g.Works I Q x := by
  intro y z hy hz ay az same
  obtain ⟨j,hj,ne,yj,_⟩ := r.candidate hy ay
  have yi := (ay i r.read).trans r.value
  have yi' := (ay i r.read).trans (az i r.read).symm
  have full : total y ≤ y i + y j := by rw [hy.ok.2,yi,yj,r.sum]; exact Nat.le_refl _
  rw [← same_pair ne (hy.ok.2.trans hz.2.symm) full yi' (same j (sub hj))]
  exact hy.yes

theorem complement (unit : b = 1) (sub : g.others I i a b ⊆ Q) : g.Works I Q x := by
  intro y z hy hz ay az same
  have zi := (az i r.read).trans r.value
  have sum := r.sum
  obtain ⟨j,ne,uj,eq⟩ := one_left (i := i) hz (by omega)
  rw [zi,← unit] at eq
  by_cases yes : g.Good (pair i a j b)
  · rw [eq]; exact yes.yes
  have miss : j ∉ I := by
    intro hj
    have := (az j hj).trans (r.zero j hj ne.symm)
    omega
  have yj := (same j (sub (mem_others.mpr ⟨miss,yes⟩))).trans uj
  have yi := (ay i r.read).trans r.value
  have full : total y ≤ y i + y j := by rw [hy.ok.2,yi,yj]; omega
  rw [← same_pair ne (hy.ok.2.trans hz.2.symm) full (yi.trans zi.symm)
    (yj.trans uj.symm)]
  exact hy.yes

theorem small (fit : I.length ≤ g.k/2 + 1) (run : g.Run t)
    (touched : ∀ j ∈ g.choices I i a b, ∃ l ∈ I, l ∈ t.path (pair i a j b)) :
    g.Finish I x := by
  obtain ⟨p,j,u,v⟩ := last_pair (E := [i]) t a b ⟨i,by simp⟩ r.exists_choice
  have pi : p = i := List.mem_singleton.mp u.1
  subst p
  let Q := t.path (pair i a j b)
  have h := mem_choices.mp v.1
  have ij : i ≠ j := fun e => h.1 (e ▸ r.read)
  have len : Q.length ≤ g.D := run.within _ h.2.ok
  obtain ⟨l,hl,seen⟩ := touched j v.1
  have charge (U : List (Fin m)) (nd : U.Nodup) (out : ∀ j ∈ U, j ∉ I) (sub : U ⊆ Q) :
      I.length + U.length ≤ g.D + g.k/2 := by
    have miss : l ∉ U := fun h => out _ h hl
    have enough := disjoint_length (E := [l]) (Q := Q) (by simp) nd
      (by simpa using miss) (by simpa [Q] using seen) sub
    simp only [List.length_cons,List.length_nil] at enough
    omega
  by_cases ask : j ∈ Q
  · exact ⟨_,charge _ choices_nd (fun _ hj => (mem_choices.mp hj).1) (v.2 ask),
      r.correct (fun _ h => h)⟩
  have unit : b = 1 := by
    have := r.rest
    by_cases big : 2 ≤ b
    · exact False.elim (ask (run.required h.2 ij.symm (by rw [right ij]; exact big)
        (by rw [left]; exact r.first)))
    omega
  have all : g.others I i a b ⊆ Q := by
    intro k hk
    apply Decidable.byContradiction
    intro hole
    obtain ⟨out,no⟩ := mem_others.mp hk
    have ik : i ≠ k := fun e => out (e ▸ r.read)
    have ok := pair_ok (g := g) ik r.sum (r.value ▸ r.good.ok.1 i)
      (by rw [unit]; exact g.pos k)
    apply no
    refine ⟨ok,run.replay h.2 ok ?_⟩
    intro z hz
    have zj : z ≠ j := fun e => ask (e ▸ hz)
    have zk : z ≠ k := fun e => hole (e ▸ hz)
    simp [pair,zj,zk]
  exact ⟨_,charge _ others_nd (fun _ hj => (mem_others.mp hj).1) all,
    r.complement unit (fun _ h => h)⟩

theorem large_first (fit : I.length ≤ g.k/2 + 1) (big : 2 ≤ a) : g.Finish I x := by
  obtain ⟨t,run⟩ := g.run
  apply r.small fit run
  intro j hj
  have h := mem_choices.mp hj
  have ij : i ≠ j := fun e => h.1 (e ▸ r.read)
  exact ⟨i,r.read,run.required h.2 ij (by rw [left]; exact big)
    (by rw [right ij]; exact r.rest)⟩

end Reply

private theorem prefix_eval (t : Tree m) (w x : Row m) (n : Nat)
    (len : (t.path x).length ≤ n) (same : Agree ((t.path w).take n) w x) :
    t.eval w = t.eval x := by
  induction t generalizing n with
  | leaf => rfl
  | ask i next ih =>
    cases n with
    | zero => simp [Tree.path] at len
    | succ n =>
      rw [Tree.path,List.take_succ_cons] at same
      have eq := same i (by simp)
      rw [Tree.path,List.length_cons] at len
      rw [Tree.eval,Tree.eval,eq]
      exact ih _ n (by omega) (by
        rw [← eq]
        exact fun j hj => same j (List.mem_cons_of_mem i hj))

theorem zero_path (shallow : g.D ≤ g.k/2 + 1) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  obtain ⟨t,run⟩ := g.run
  let w : Row m := fun _ => 0
  let I := (t.path w).take g.D
  have len : I.length ≤ g.D := by rw [List.length_take]; omega
  have fits : I.length ≤ g.D + g.k/2 := by omega
  apply plan I fits
  intro x h
  by_cases pos : ∃ i ∈ I, 0 < x i
  · obtain ⟨i,hi,p⟩ := pos
    rcases split_reply h fits hi p with done | ⟨b,r⟩
    · exact done
    apply r.small (by omega) run
    intro j _
    cases t with
    | leaf => simp [I,Tree.path] at hi
    | ask l next =>
      have one : 0 < g.D := Nat.lt_of_lt_of_le (List.length_pos_of_mem hi) len
      have mem : l ∈ I := by
        unfold I
        rw [Tree.path,show g.D = (g.D-1)+1 by omega,List.take_succ_cons]
        simp
      exact ⟨l,mem,by simp [Tree.path]⟩
  have zero (z) (ok : g.OK z) (same : Agree I z x) : t.eval w = g.vote z := by
    rw [← run.solves z ok]
    apply prefix_eval _ _ _ _ (run.within z ok)
    intro j hj
    exact (Nat.eq_zero_of_not_pos (fun p => pos ⟨j,hj,p⟩ : ¬0 < x j)).symm.trans (same j hj).symm
  refine ⟨[],by simpa using fits,?_⟩
  intro _ z _ hz _ az _
  change g.vote z = true
  rw [← zero z hz az,zero x h.ok (fun _ _ => rfl)]
  exact h.yes

#print axioms Reply.large_first
#print axioms zero_path

end Transfers.ExactTotal.Game
