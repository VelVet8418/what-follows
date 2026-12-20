import TriSpare

/-!
# Finishing the list when the reserved zero has been observed
-/

namespace Transfers.Triple.Spare

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

variable (o : Spare c z t M j a b T S q)
include o

theorem locate (perm : (g :: f :: Q).Perm (j :: M)) :
    Q.Nodup ∧ Q ⊆ j :: M ∧ Q.length = T.length + S.length + 2 ∧
      g ∉ Q ∧ f ∉ Q ∧ g ≠ f ∧ g ∈ j :: M ∧ f ∈ j :: M := by
  have nd := perm.symm.nodup o.nd
  have len := perm.length_eq
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  simp only [List.length_cons,o.count] at len
  exact ⟨nd.2.2,fun {_} h => perm.subset (by simp [h]),by omega,
    nd.1.2,nd.2.1,nd.1.1,perm.subset List.mem_cons_self,perm.subset (by simp)⟩

theorem hidden_donor (perm : (g :: j :: Q).Perm (j :: M))
    (hist : Choice M a b (T ++ S ++ [q,t]) (provisional z j a b q) Q r)
    (asked : a ∈ Q ∨ b ∈ Q) : Deal c z t M j a b T Q g j r (z j) := by
  obtain ⟨nd,sub,len,_,miss,gj,gm,_⟩ := o.locate perm
  obtain ⟨h,sp,first,game⟩ := hist
  obtain ⟨rh,_,fit,off⟩ := o.recorded sub sp game
  obtain ⟨P,F,tr,vals,_⟩ := game
  have paid := tr.paid o.nd (o.opt.member sp) nd sub
  have seen := first asked
  simp only [chargeIf,ite_eq_left seen,ite_eq_right miss,List.nil_append,List.singleton_append] at paid
  have count := paid.length_eq
  rw [List.length_cons] at count
  have lc : P.length = (T ++ S ++ [q]).length := by
    rw [List.length_append,List.length_append,List.length_singleton];omega
  have pv := (Trace.pieces vals).1
  have taken : P.map r = T ++ S ++ [q] := by
    rw [pv,lc]
    simpa only [List.append_assoc,List.singleton_append] using
      (List.take_left (l₁ := T ++ S ++ [q]) (l₂ := [t]))
  have all := paid.symm.map r
  rw [List.map_cons,rh,taken] at all
  refine ⟨perm,(List.mem_cons.mp gm).resolve_left gj,o.pos,o.small,o.bound,?_,?_,
    fit,off,.inr ⟨h,seen,sp,rh⟩⟩
  · rw [o.total,all.sum_nat]
    simp only [List.sum_cons,List.sum_append,List.sum_nil]
    omega
  · refine ⟨0 :: (S ++ [q]),?_,?_⟩
    · apply all.trans
      rw [List.append_assoc]
      exact List.perm_middle.symm
    · intro k hk
      simp at hk
      rcases hk with e | hs | e
      · omega
      · exact o.low k hs
      · rw [e]; exact o.last

theorem seen_donor (perm : (g :: f :: Q).Perm (j :: M))
    (hist : Choice M a b (T ++ S ++ [q,t]) (provisional z j a b q) Q r)
    (asked : a ∈ Q ∨ b ∈ Q) (seenJ : j ∈ Q) : Deal c z t M j a b T Q g f r (payLast q) := by
  obtain ⟨nd,sub,len,mg,mf,_,gm,fm⟩ := o.locate perm
  obtain ⟨h,sp,first,game⟩ := hist
  obtain ⟨rh,rj,fit,off⟩ := o.recorded sub sp game
  obtain ⟨P,F,tr,vals,_⟩ := game
  have paid := tr.paid o.nd (o.opt.member sp) nd sub
  have seen := first asked
  simp only [chargeIf,ite_eq_left seen,ite_eq_left seenJ,List.singleton_append] at paid
  have count := paid.length_eq
  rw [List.length_cons,List.length_cons] at count
  have lc : P.length = (T ++ S).length := by rw [List.length_append];omega
  have taken := (Trace.pieces vals).1
  rw [lc,List.take_left] at taken
  have all := paid.symm.map r
  rw [List.map_cons,List.map_cons,rj,rh,taken] at all
  have gi : g ∈ M := (List.mem_cons.mp gm).resolve_left (fun e => mg (e ▸ seenJ))
  have fi : f ∈ M := (List.mem_cons.mp fm).resolve_left (fun e => mf (e ▸ seenJ))
  obtain ⟨bound,pos,low,eq⟩ := o.balance
  have := o.high f fi
  have := o.small
  refine ⟨perm,gi,pos,low,by omega,?_,?_,fit,off,.inr ⟨h,seen,sp,rh⟩⟩
  · rw [o.total,all.sum_nat]
    simp only [List.sum_cons,List.sum_append]
    omega
  · refine ⟨quoteDonor (z j) q :: 0 :: S,?_,?_⟩
    · exact all.trans ((List.perm_middle.symm.cons _).trans List.perm_middle.symm)
    · intro k hk
      simp at hk
      rcases hk with e | e | hs
      · omega
      · omega
      · exact o.low k hs

end Transfers.Triple.Spare
