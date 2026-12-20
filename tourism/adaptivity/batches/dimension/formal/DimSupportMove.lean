import DimSupportTools

/-!
# Support failure by transfer to an empty position
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


structure Live (c x : Row m) (R h k : Nat) (u v : Int) : Prop where
  feasible : Feasible c R x
  num : (Match.positives x).length = h
  yes : voteN c h k u v x = true

def Change (c : Row m) (R : Nat) (f : Row m → Bool) (x : Row m) (a b : Fin m) : Prop :=
  ∃ y, Feasible c R y ∧ f x ≠ f y ∧ Transfer a b x y

theorem Change.openAt {f : Row m → Bool} {rule : Rule m}
    (ch : Change c R f x a b) (hx : Feasible c R x) (reply : Follows rule Q x)
    (aq : a ∉ Q) (bq : b ∉ Q) : OpenAt c R f rule Q := by
  obtain ⟨y,hy,ne,tr⟩ := ch
  exact ⟨x,y,hx,hy,ne,reply,Batch.transfer_agree tr aq bq⟩

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem live (hx : Feasible c R x) (num : cells x O + cells x Y + cells x J = h)
    (pass : AboveN (other c x) k v) : Live c x R h k u v := by
  have eq := (p.count x).trans num
  exact ⟨hx,eq,voteN_true.mpr ⟨p.first_pass hx eq,pass⟩⟩

theorem strong (good : Live c x R h k u v) (two : 2 ≤ x a) (empty : x b = 0) :
    Change c R (voteN c h k u v) x a b := by
  have ab : a ≠ b := by intro e; rw [e,empty] at two; omega
  obtain ⟨y,hy,tr⟩ := Batch.move_unit good.feasible ab (by omega) (by rw [empty]; exact p.lim.pos b)
  refine ⟨y,hy,?_,tr⟩
  intro eq
  apply p.first_fail hy _ (eq.symm.trans good.yes)
  have sub : b :: Match.positives x ⊆ Match.positives y := by
    intro e he
    apply Compact.positive_mem.mpr
    rcases List.mem_cons.mp he with eb | hp
    · rw [eb,tr.gain]
      omega
    have pos := Compact.positive_mem.mp hp
    by_cases ea : e = a
    · subst e
      have := tr.loss
      omega
    have ne : e ≠ b := by intro e; rw [e,empty] at pos; omega
    rw [← tr.off e ea ne]
    exact pos
  have miss : b ∉ Match.positives x := by simp [Compact.positive_mem,empty]
  have := (List.nodup_cons.mpr ⟨miss,Compact.positive_nd x⟩).length_le_of_subset sub
  rw [List.length_cons,good.num] at this
  exact this

theorem tight : v + 2 = (↑(Y.map c).sum : Int) := by
  apply Decidable.byContradiction
  intro ne
  let l : Row m := fun a => if a = j then 0 else 1
  let rule : Rule m := fun _ a => if a ∈ O then z a else if a ∈ Y then 0 else l a
  apply obstruction p.ok rule
  intro Q _ bound
  obtain ⟨a,ay,aq⟩ := untouched (Q := Q) p.ynd (by rw [p.ys]; have := p.short; omega)
  let g : Row m := fun b => if b = a then 2 else 0
  obtain ⟨x,xo,xy,xj⟩ := p.assemble z g l
  have sy : Single x Y a 2 0 :=
    ⟨ay,by simp [xy a ay,g],fun b hb ba => by simp [xy b hb,g,ba]⟩
  have sj : Single x J j 0 1 :=
    ⟨p.jj,by simp [xj j p.jj,l],fun b hb bj => by simp [xj b hb,l,bj]⟩
  have dy := sy.data p.ynd
  have dj := sj.data p.jnd
  simp at dy dj
  have pos := List.length_pos_of_mem p.jj
  have : 0 < z i := p.positive i p.oi
  have hx : Feasible c R x := by
    apply p.valid
    · intro b hb
      rw [xo b hb]
      exact p.fit b hb
    · intro b hb
      have := p.highY hb
      by_cases e : b = a
      · rw [e,sy.atA]
        subst b
        omega
      rw [sy.away b hb e]
      omega
    · intro b hb
      have := p.lim.pos b
      by_cases e : b = j
      · rw [e,sj.atA]
        omega
      rw [sj.away b hb e]
      omega
    rw [List.map_congr_left xo,p.mass]
    omega
  have good : Live c x R h k u v := by
    apply p.live hx
    · rw [cells_full (Q := O) (fun b hb => by rw [xo b hb]; exact p.positive b hb),p.os]
      have := p.js
      omega
    exact p.witness hx (by have := p.second; omega)
  have rep : Follows rule Q x := by
    intro A b C e
    rcases p.members b with bo | by' | bj
    · simp [rule,bo,xo b bo]
    · have ba : b ≠ a := fun be => aq (by simp [e,be])
      have no : b ∉ O := fun h => p.oy h by'
      simp [rule,no,by',sy.away b by' ba]
    have no : b ∉ O := fun h => p.oj h bj
    have ny : b ∉ Y := fun h => p.yj h bj
    simp [rule,no,ny,xj b bj]
  have jy : j ∉ Y := fun h => p.yj h p.jj
  obtain ⟨b,hb,bq⟩ := untouched (Q := a :: Q) (List.nodup_cons.mpr ⟨jy,p.ynd⟩)
    (by rw [List.length_cons,List.length_cons,p.ys]; have := p.short; omega)
  rw [List.mem_cons,not_or] at bq
  have empty : x b = 0 := by
    rcases List.mem_cons.mp hb with e | by'
    · rw [e,sj.atA]
    exact sy.away b by' bq.1
  exact (p.strong good (by rw [sy.atA]; exact Nat.le_refl _) empty).openAt hx rep aq bq.2

end Support

#print axioms Support.tight

end Transfers.Dimension
