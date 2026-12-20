import TriShortCore

/-!
# No ordinary place and at least one movable companion

A first witness reply still allows either split. Two such replies leave
the boundary role hidden. The last witness entry or the tail can pay for
the increment there.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

theorem raise_hidden (hx : Feasible c R x) (cut : One.Cut x 3 t u X)
    (ng : g ∈ X) (room : x g + 1 ≤ c g) (gw : g ∉ W)
    (wd : W.Nodup) (len : W.length = 3) (pass : v < (↑(W.map (other c x)).sum : Int))
    (hi : i ∉ X) (pos : 0 < x i) (mq : g ∉ Q) (iq : i ∉ Q) :
    ∃ y, Feasible c R y ∧ voteN c 3 3 u v y = true ∧ Agree Q y x := by
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx (show i ≠ g from fun e => hi (e ▸ ng)) pos room
  refine ⟨y,hy,voteN_true.mpr ⟨⟨X,cut.nd,cut.len,?_⟩,W,wd,len,?_⟩,
    (Batch.transfer_agree tr iq mq).symm⟩
  · have eq := move_sum cut.nd tr
    rw [ite_eq_left ng,ite_eq_right hi] at eq
    have := cut.cap
    omega
  · have eq := move_sum wd tr
    rw [ite_eq_right gw] at eq
    have := sum_other hx W
    have := sum_other hy W
    omega

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

theorem split_short (roles : Roles A α t B C) (l : Layout c R v p L A W α t x)
    (split : Split c v W t a b) (mass : (W.map x).sum = a + t + b)
    (small : d = 3) (moving : B ≠ []) : False := by
  obtain ⟨j,hj,z,hz,tr,cross,zp,eq⟩ := n.fail_row s l
  have za : Agree A z α := fun i hi => (eq i (n.ae hi)).trans (l.xa i hi)
  have old : One.Cut z 3 t u (p :: A) :=
    ⟨List.nodup_cons.mpr ⟨cross.mi,cross.nd⟩,cross.len,by simpa using cross.cap,
      by intro i hi
         rcases List.mem_cons.mp hi with rfl | h
         · exact cross.low
         · exact cross.high i h,
      by intro i hi; simp at hi; exact cross.small _ hi.1 hi.2⟩
  have nd := n.short_clean s roles
  obtain ⟨w,hw⟩ := replay_start z n.wd (show W.length = [a,t,b].length from n.lw)
  obtain ⟨m₀,hm⟩ := replay_start z nd
    (show (p :: B).length = (B.map α ++ [t]).length by simp)
  let H := Overlay W (Replay W [a,t,b] z) (Replay (p :: B) (B.map α ++ [t]) z)
  have rule : Extends H := Extends.overlay W (replay_step n.wd) (replay_step nd)
  apply obstruction s.ok rule (show H [] (mix W m₀ w) from ⟨_,_,hw,hm,rfl⟩)
  rintro Q _ _ ⟨w,r,wh,rh,rfl⟩ len
  obtain ⟨hr,g,D,cut,rg,gm,last,_,inside,_⟩ := n.short_turn s roles hz za old zp
    (Nat.le_succ _) rh
  have away (i) (hi : i ∈ W) : i ∉ g :: D := by
    intro mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact n.short_w s roles hi gm
    · exact (inside i h).elim (n.short_w s roles hi) (fun hc => n.wa hi (roles.ca hc))
  have gw : g ∉ W := fun h => away _ h List.mem_cons_self
  have rm : (W.map r).sum = a + t + b := by
    have same (i) (hi : i ∈ W) : r i = x i :=
      (rh.written.2 i (n.short_w s roles hi)).trans (eq i (n.we hi))
    rw [List.map_congr_left same,mass]
  obtain ⟨feas,no⟩ := split.dark hr rm cut away (wh.rebase r).written
  have base := (split.base hr rm (wh.rebase r).written).1
  obtain ⟨P,F,trace,vals,off⟩ := wh
  by_cases early : P.length ≤ 1
  · obtain ⟨w',h',same⟩ := trace.change n.wd vals off
      (show W.length = [a,t+1,b-1].length from n.lw) (first_same a early)
    obtain ⟨hy,yes⟩ := split.shift hr rm cut away rg (h'.rebase r).written
    refine ⟨_,_,feas,hy,fun e => no (voteN_true.mp (e.trans yes)).1,fun _ _ => rfl,?_⟩
    intro i hi
    simp [mix,same i hi]
  have gq : g ∉ Q := by
    intro meet
    have pn := (List.nodup_append.mp (trace.perm.symm.nodup n.wd)).1
    have disj : ∀ i ∈ P, i ∉ p :: B := fun i hi => n.short_w s roles (trace.inside hi)
    have sub : P ++ (p :: B) ⊆ Q :=
      fun {_} hk => (List.mem_append.mp hk).elim (fun h => trace.asked h)
        (fun h => last meet h)
    have cnt := (append_nd pn nd disj).length_le_of_subset sub
    have := List.length_pos_iff.mpr moving
    rw [List.length_append,List.length_cons] at cnt
    omega
  have donor : ∃ i, i ∉ g :: D ∧ 0 < mix W r w i ∧ i ∉ Q := by
    by_cases two : P.length = 2
    · have free := (Trace.pieces vals).2
      rw [two] at free
      obtain ⟨i,hi,val⟩ := List.mem_map.mp (show b ∈ F.map w by rw [free]; simp)
      exact ⟨i,away i (trace.hidden hi),by rw [mix_in _ _ (trace.hidden hi),val]; exact split.pb,
        trace.free i hi⟩
    have full := trace.full n.wd (by omega)
    have jw := fun h => s.disj (n.we h) hj
    have jm := n.short_l s roles hj
    have jd : j ∉ g :: D := by
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact jm gm
      exact (inside j h).elim jm (fun hc => s.disj (n.ae (roles.ca hc)) hj)
    exact ⟨j,jd,by rw [mix_off _ _ jw,rh.written.2 _ jm]; exact cross.pos,
      fun h => jw (full h)⟩
  obtain ⟨i,hi,pos,iq⟩ := donor
  have room : mix W r w g + 1 ≤ c g := by
    rw [mix_off _ _ gw,rg]
    exact n.short_fit s roles gm
  have pass : v < (↑(W.map (other c (mix W r w))).sum : Int) := by
    have := sum_other base W
    have sum := ((show Replay W [a,t,b] z Q w from ⟨P,F,trace,vals,off⟩).rebase r).written.1.sum_nat
    simp only [List.sum_cons,List.sum_nil] at sum
    have := split.pass
    omega
  obtain ⟨y,hy,yes,same⟩ := raise_hidden base
    (mix_cut cut away (split.standard (trace.values vals))) List.mem_cons_self room gw
    n.wd n.lw pass hi pos gq iq
  exact ⟨_,y,feas,hy,fun e => no (voteN_true.mp (e.trans yes)).1,fun _ _ => rfl,same⟩

end Normal

#print axioms Normal.split_short

end Transfers.Triple
