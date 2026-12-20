import TriSeen

/-!
# Neither special position has been asked

At the final question, reduce the donor reply or the last ordinary
reply if needed. This leaves t+1 units at the two hidden positions.
-/

namespace Transfers.Triple.Spare

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

variable (o : Spare c z t M j a b T S q)
include o

theorem blind (perm : (g :: f :: i :: Q).Perm (j :: M))
    (hist : Choice M a b (T ++ S ++ [q,t]) (provisional z j a b q) Q r)
    (untouched : ¬ (a ∈ i :: Q ∨ b ∈ i :: Q)) :
    ∃ r', Agree Q r' r ∧ Deal c z t M j a b T (i :: Q) g f r' 1 := by
  obtain ⟨nd,sub,len,_,_,_,_,_⟩ := o.locate perm
  obtain ⟨fresh,qn⟩ := List.nodup_cons.mp nd
  rw [List.length_cons] at len
  have sub' : Q ⊆ j :: M := fun _ h => sub (List.mem_cons_of_mem _ h)
  obtain ⟨sg,sf⟩ := last_special o.opt perm (not_or.mp untouched).1 (not_or.mp untouched).2
  have inf := o.opt.member sf
  have ing := o.opt.member sg
  have paidJ : j ∈ i :: Q := by
    have gj : j ≠ g := fun e => o.jm (e ▸ ing)
    have fj : j ≠ f := fun e => o.jm (e ▸ inf)
    simpa [gj,fj] using perm.mem_iff.mpr List.mem_cons_self
  obtain ⟨h,sp,_,game⟩ := hist
  obtain ⟨_,rj,fit,off⟩ := o.recorded sub' sp game
  obtain ⟨P,F,tr,vals,_⟩ := game
  have miss : h ∉ Q := by
    intro hq
    apply untouched
    rcases sp with rfl | rfl
    · exact .inl (List.mem_cons_of_mem _ hq)
    · exact .inr (List.mem_cons_of_mem _ hq)
  have paid := tr.paid o.nd (o.opt.member sp) qn sub'
  simp only [chargeIf,ite_eq_right miss,List.nil_append] at paid
  let answer := if i = j then z j - 1 else q - 1
  let w := answerAt r i answer
  have wi : w i = answer := by simp [w,answerAt]
  have same : Agree Q w r := by
    intro k hk
    have ki : k ≠ i := fun e => fresh (e ▸ hk)
    simp [w,answerAt,ki]
  have small := o.small
  have pos := o.pos
  have limit := o.last
  have hi := o.high f inf
  have bound := o.bound
  have ass : answer ≤ c i := by
    rcases List.mem_cons.mp (sub List.mem_cons_self) with ij | im
    · simp [answer,ij]; omega
    have := o.high i im
    unfold answer
    split <;> omega
  have shape : ((i :: Q).map w).Perm (T ++ (S ++ [z j - 1, q])) ∨
      ((i :: Q).map w).Perm (T ++ (S ++ [quoteDonor (z j) q, q - 1])) := by
    rw [List.map_cons,wi,List.map_congr_left same]
    by_cases ij : i = j
    · left
      have no : j ∉ Q := fun e => fresh (ij ▸ e)
      rw [ite_eq_right no,List.nil_append] at paid
      have lc : P.length = (T ++ S ++ [q]).length := by
        have := paid.length_eq
        rw [List.length_append,List.length_append,List.length_singleton]
        omega
      have pv := (Trace.pieces vals).1
      have taken : P.map r = T ++ (S ++ [q]) := by
        rw [pv,lc]
        simpa only [List.append_assoc,List.singleton_append] using
          (List.take_left (l₁ := T ++ S ++ [q]) (l₂ := [t]))
      have all := paid.symm.map r
      rw [taken] at all
      have ans : answer = z j - 1 := ite_eq_left ij
      rw [ans]
      exact (all.cons _).trans (List.perm_middle.symm.trans
        (List.Perm.append_left T List.perm_middle.symm))
    · right
      have yes := (List.mem_cons.mp paidJ).resolve_left (Ne.symm ij)
      rw [ite_eq_left yes,List.singleton_append] at paid
      have lc : P.length = (T ++ S).length := by
        have := paid.length_eq
        rw [List.length_cons] at this
        rw [List.length_append]; omega
      have taken := (Trace.pieces vals).1
      rw [lc,List.take_left] at taken
      have all := paid.symm.map r
      rw [List.map_cons,rj,taken] at all
      have ans : answer = q - 1 := ite_eq_right ij
      rw [ans]
      apply (all.cons _).trans
      rw [← List.append_assoc]
      exact ((List.Perm.swap _ _ []).append_right (T ++ S)).trans List.perm_append_comm
  obtain ⟨D,values,mass,low⟩ : ∃ D, ((i :: Q).map w).Perm (T ++ D) ∧
      D.sum + 1 = S.sum + q + z j ∧ ∀ n ∈ D, n ≤ t := by
    rcases shape with left | right
    · refine ⟨_,left,by simp; omega,?_⟩
      intro n hn
      simp at hn
      rcases hn with hs | e | e
      · exact o.low _ hs
      · omega
      · omega
    · refine ⟨_,right,?_,?_⟩
      · simp only [List.sum_append,List.sum_cons,List.sum_nil]
        by_cases e : q = 0 <;> simp [quoteDonor,e] <;> omega
      · intro n hn
        have := o.balance.1
        simp at hn
        rcases hn with hs | e | e
        · exact o.low _ hs
        · omega
        · omega
  refine ⟨w,same,perm,ing,Nat.lt_succ_self _,by omega,by omega,?_,⟨D,values,low⟩,?_,?_,
    .inl ⟨sf,rfl⟩⟩
  · rw [o.total,values.sum_nat,List.sum_append]
    omega
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hq
    · rw [wi]; exact ass
    · rw [same _ hq]; exact fit _ hq
  · intro k hk
    have ki : k ≠ i := fun e => hk (e ▸ sub List.mem_cons_self)
    simp [w,answerAt,ki,off k hk]

#print axioms blind

end Transfers.Triple.Spare
