import TriAlternative
import TriKeyBound

/-!
# A second eligible witness when ordinary positions are available
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

namespace Alternative
variable (o : Alternative c R d u v E L W C t p a b)
  (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
  (roles : Roles A α t B C)
include o n s roles

theorem close (hj : j ∈ L) (hz : Feasible c R z) (cross : Cross c z 3 u p j A t)
    (za : Agree A z α) (zp : z p = t)
    (amount : ((W.erase a).map z).sum = reserve c R d u L t)
    (deal : Deal c z t (enlarged E A W B p a) j a b (B.map z) Q g f r q) :
    ∃ x y, Reserve c R (voteN c 3 3 u v)
      (j :: enlarged E A W B p a) C.length x y ∧
      ∀ k, k ≠ g → k ≠ f → x k = r k ∧ y k = r k := by
  have record := o.build n s roles hj za
  obtain ⟨S,vals,low⟩ := deal.vals
  obtain ⟨x,y,D,e,_,yf,off⟩ := Jump.complete hz cross record deal.perm vals low
    deal.off deal.fit (record.room _ deal.inM) deal.pos deal.low deal.space
    (by rw [zp]; exact deal.total)
  have sub : C ⊆ D := fun _ hi => e.fixed _ hi
  have yc : Agree C y α := fun i hi =>
    (e.off i (record.fixed i hi)).2.trans (za i (roles.ca hi))
  have yvals := e.yvals
  rw [List.map_congr_left za] at yvals
  have pair : Pair c R u t (j :: enlarged E A W B p a) C z x y g D := by
    refine ⟨e.hx,e.hy,e.cut,e.raised,e.xg.trans zp,e.yg.trans (congrArg (·+1) zp),
      e.gf.1,sub,e.inside,record.fixed,fun i hi => (yc i hi).symm ▸ roles.large i hi,
      fun ne _ hi => roles.keep_large ne yvals hi,?_,e.off⟩
    intro i hi
    by_cases ig : i = g
    · rw [ig,e.yg,zp]; exact Nat.le_refl _
    by_cases id : i ∈ D
    · exact roles.keep_small n.ad (List.nodup_cons.mp e.raised.nd).2 sub yc yvals id hi
    exact Nat.le_trans (e.raised.low i (by simp [ig,id])) (Nat.le_succ _)
  have fixed (k) (hk : k ∈ W.erase a) : y k = z k :=
    (e.off k (hidden n s roles hj hk)).2
  have existsZero : ∃ h, (h = a ∨ h = b) ∧ y h = 0 := by
    rcases deal.zero with ⟨special,one⟩ | ⟨h,seen,special,zero⟩
    · exact ⟨f,special,by rw [yf,one]⟩
    · have nd := deal.perm.symm.nodup record.nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      exact ⟨h,special,(off h (fun eq => nd.1.2 (eq ▸ seen))
        (fun eq => nd.2.1 (eq ▸ seen))).2.trans zero⟩
  obtain ⟨h,special,zero⟩ := existsZero
  have second := o.zero_pass n s e.hy (by rw [List.map_congr_left fixed,amount]) special zero
  refine ⟨x,y,pair.high_reserve second (roles.cn n.ad) (n.wd.erase a) ?_
    (fun _ => hidden n s roles hj) ?_ ?_ ?_,off⟩
  · have := roles.lengths n.la
    rw [List.length_erase_of_mem o.aw,n.lw]
    omega
  · exact fun _ hw hc => n.wa (List.mem_of_mem_erase hw) (roles.ca hc)
  · intro i hi
    have hw := List.mem_of_mem_erase hi
    rw [fixed i hi]
    exact cross.small i (n.wp s hw) (n.wa hw)
  · exact fun _ hi => Nat.le_trans n.room (s.high _ (n.we (List.mem_of_mem_erase hi)))

theorem impossible (long : 3 < d) : False := by
  obtain ⟨x,l,zero,amount⟩ := n.placed s o.aw (Nat.le_trans (n.reserve_le s) (n.k_le_t s))
  obtain ⟨j,hj,z,hz,_,cross,zp,eq⟩ := n.fail_row s l
  have za : Agree A z α := fun i hi => (eq i (n.ae hi)).trans (l.xa i hi)
  have zw (i) (hi : i ∈ W.erase a) : z i = x i :=
    eq i (n.we (List.mem_of_mem_erase hi))
  have amt : ((W.erase a).map z).sum = reserve c R d u L t := by
    rw [List.map_congr_left zw,amount]
  obtain ⟨S,q,values,_⟩ := split_last ((ordinary E A W).map z) (by
    rw [List.length_map]; have := n.len s; omega)
  have spare := o.spare n s roles hj hz cross za ((eq a (n.we o.aw)).trans zero) zp values
  have proof : Plays (j :: enlarged E A W B p a) z
      (Reserve c R (voteN c 3 3 u v) (j :: enlarged E A W B p a) C.length) :=
    spare.play (o.close n s roles hj hz cross za zp amt)
  have le := play_lower s.ok proof
  have eq := roles.count s n.toShape
  simp only [enlarged,pool,List.length_cons,List.length_append] at le eq
  omega

end Alternative

#print axioms Alternative.impossible

end Transfers.Triple
