import DimBlock
import DimJointPlan
import DimOrient

/-!
# A transfer after the penultimate answer
-/

namespace Transfers.Dimension

variable {m : Nat} {c x y z r : Row m} {R h k d s t b C : Nat} {u v : Int}
variable {A H B D X Y Q : List (Fin m)} {p q i j : Fin m} {K L : List Nat}
variable {hold : Bool} {rule : Rule m}

theorem drop_at_cut (hx : Feasible c R x) (cut : One.Cut x h s (u+1) X)
    (yes : voteN c h k u v x = true) (follow : Follows rule Q x)
    (high : ∃ a ∈ X, a ∉ Q ∧ s < x a)
    (low : ∃ w, w ∉ X ∧ w ∉ Q ∧ x w < s ∧ x w < c w) :
    OpenAt c R (voteN c h k u v) rule Q := by
  obtain ⟨a,ax,aq,big⟩ := high
  obtain ⟨w,wx,wq,small,fit⟩ := low
  have aw : a ≠ w := fun e => wx (e ▸ ax)
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx aw (by omega) fit
  have sum := transfer_sum tr cut.nd
  rw [ite_eq_right wx,ite_eq_left ax] at sum
  have cap := cut.cap
  have no : ¬ AboveN y h u := by
    apply below_top (s := s) cut.nd cut.len (by omega)
    · intro e he
      by_cases ea : e = a
      · subst e
        have := tr.loss
        omega
      rw [← tr.off e ea (fun h => wx (h ▸ he))]
      exact cut.high e he
    · intro e he
      by_cases ew : e = w
      · subst e
        rw [tr.gain]
        exact small
      rw [← tr.off e (fun h => he (h ▸ ax)) ew]
      exact cut.low e he
  exact ⟨x,y,hx,hy,(fun h => no (voteN_true.mp (h.symm.trans yes)).1),
    follow,Batch.transfer_agree tr aq wq⟩

def OneFree (B Q : List (Fin m)) : Prop := ∃ a ∈ B, B ⊆ a :: Q

theorem Slots.penultimate (sl : Slots B Q L z r p q D) (hit : p ∈ Q ∨ q ∈ Q) :
    OneFree B Q := by
  rcases hit with h | h
  · exact ⟨q,sl.second,sl.first_seen h⟩
  exact ⟨q,sl.second,fun {_} ha => List.mem_cons_of_mem _ (sl.last_seen h ha)⟩

private theorem commit (ep : EndPair c z r x y R h k u v A B X p q s t b)
    (ts : s ≤ t) (follows : Follows rule Q y)
    (paid : p ∈ Q ∨ q ∈ Q → OneFree B Q) (last : hold = true → p ∈ Q → B ⊆ Q)
    (donor : OneFree B Q → (hold = true → B ⊆ Q) → ∃ a ∈ A, a ∉ B ∧ a ∉ Q ∧ s < z a)
    (recipient : OneFree B Q → ∃ a, a ∉ A ∧ a ∉ B ∧ a ∉ Q ∧ z a < s ∧ z a < c a) :
    OpenAt c R (voteN c h k u v) rule Q := by
  by_cases hit : p ∈ Q ∨ q ∈ Q
  · have enough := paid hit
    apply drop_at_cut ep.hy ep.cut ep.yes follows
    · by_cases pq : p ∈ Q
      · obtain ⟨a,aa,ab,aq,big⟩ := donor enough (fun h => last h pq)
        exact ⟨a,ep.keep aa,aq,by rw [ep.fixed a ab]; exact big⟩
      exact ⟨p,ep.role,pq,by rw [ep.high]; omega⟩
    · obtain ⟨a,aa,ab,aq,little,fit⟩ := recipient enough
      exact ⟨a,ep.sep a aa ab,aq,by rw [ep.fixed a ab]; exact little,
        by rw [ep.fixed a ab]; exact fit⟩
  refine ⟨y,x,ep.hy,ep.hx,(fun h => ep.no (h.symm.trans ep.yes)), follows,?_⟩
  intro a ha
  obtain ⟨xx,yy⟩ := ep.off a (fun e => hit (.inl (e ▸ ha))) (fun e => hit (.inr (e ▸ ha)))
  exact yy.trans xx.symm

theorem plan_open (plan : Joint.Plan c z R h k u v A H B K L s t b (c j) 0)
    (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j) (room : t + 1 ≤ c i)
    (big : ∀ w ∈ B, w ≠ i → w ≠ j → t+1 ≤ c w ∧ c j ≤ c w)
    (flex : hold = true → ∀ w ∈ B, t+1 ≤ c w ∧ c j ≤ c w)
    (nq : Q.Nodup) (outer : Rule m)
    (outside : ∀ A' a C', Q = A' ++ a :: C' → a ∉ B → z a = outer A' a)
    (donor : OneFree B Q → (hold = true → B ⊆ Q) → ∃ a ∈ A, a ∉ B ∧ a ∉ Q ∧ s < z a)
    (recipient : OneFree B Q → ∃ a, a ∉ A ∧ a ∉ B ∧ a ∉ Q ∧ z a < s ∧ z a < c a) :
    OpenAt c R (voteN c h k u v)
      (pairRule B (K ++ L) i j (t+1) (b-1) hold outer) Q := by
  obtain ⟨p,q,D,r,sl⟩ := slots z plan.nd nq plan.len
  have vals : (D.map r).Perm (K ++ L) := by rw [sl.vals]
  have clear (a) (ha : a ∈ D) : a ≠ p ∧ a ≠ q := by
    have nd := sl.nodup
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact ⟨fun e => nd.1.2 (e ▸ ha),fun e => nd.2.1 (e ▸ ha)⟩
  rcases sl.choose_roles hi hj ij room big flex with ⟨hp,hq,cp,cq,fr⟩ | ⟨hp,hq,cq,cp⟩
  · obtain ⟨x,y,X,ep⟩ := end_pair plan sl.perm vals sl.off cp cq
    apply commit ep plan.low _ sl.penultimate (by simp [fr]) donor recipient
    apply sl.follows_pair outer
    · simp [hp, ep.high]
    · simp [hq, ep.low]
    · intro a ha
      exact (ep.off a (clear a ha).1 (clear a ha).2).2
    · intro A' a C' eq miss
      rw [ep.fixed a miss]
      exact outside _ _ _ eq miss
  · obtain ⟨x,y,X,ep⟩ := end_pair plan ((List.Perm.swap p q D).trans sl.perm) vals sl.off cq cp
    apply commit ep plan.low _ (fun h => sl.penultimate h.symm)
      (fun _ => sl.last_seen) donor recipient
    apply sl.follows_pair outer
    · simp [hp, ep.low]
    · simp [hq, ep.high]
    · intro a ha
      exact (ep.off a (clear a ha).2 (clear a ha).1).2
    · intro A' a C' eq miss
      rw [ep.fixed a miss]
      exact outside _ _ _ eq miss

end Transfers.Dimension
