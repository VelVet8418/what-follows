import TriSplitPlay
import TriEnlarge

/-!
# Choosing the endpoint after observing the triple
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

namespace Trial
variable (q : Trial c z R u v W V C t a b x y g D)
include q

theorem passing (hist : Replay W [a,t,b] z Q r) :
    Feasible c R (mix W y r) ∧ voteN c 3 3 u v (mix W y r) = true := by
  have wr := (hist.rebase y).written
  obtain ⟨hy,second⟩ := q.split.base q.pair.hy q.mass_y wr
  have first := mix_cut q.pair.raised (fun _ => q.away) (q.split.standard hist.written.1)
  exact ⟨hy,voteN_true.mpr ⟨first.passes,second⟩⟩

theorem commit_pass (hist : Replay W [a,t,b] z Q r) (out : ∀ i ∈ Q, i ∉ V)
    (full : Q ⊆ W) (len : Q.length = 2) (nc : C.length = 2) :
    Hold c R (voteN c 3 3 u v) V y Q r 1 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil C (by intro h; simp [h] at nc)
  obtain ⟨k,hk,kq⟩ := untouched (Q := Q) q.split.wd (by rw [len,q.split.lw]; decide)
  have iq : i ∉ Q := fun h => q.sep i (full h) hi
  have e := q.pair
  have near := hist.written
  have small := q.split.standard near.1
  have high := mix_cut (e.high_cut (List.ne_nil_of_mem hi)) (fun _ => q.away)
    (y := r) (fun i h => Nat.le_trans (small i h) (Nat.le_succ _))
  have big : t + 1 < mix W y r i := by
    rw [mix_off _ _ (show i ∉ W from fun h => q.sep i h hi)]
    exact e.big i hi
  have low : mix W y r k < t + 1 := by rw [mix_in _ _ hk]; exact Nat.lt_succ_of_le (small k hk)
  obtain ⟨hy,yes⟩ := q.passing hist
  obtain ⟨w,hw,no,same⟩ := One.restore (Q := V ++ Q) hy high
    (List.mem_cons_of_mem _ (e.sub hi)) big (q.away hk) low (q.split.room k hk)
    (by simp [e.fixed i hi,iq]) (by simp [q.outside k hk,kq])
  have known := mix_agree out (x := y) (fun i h => (e.off i h).2) near.2
  have fixed := mix_fixed q.outside y r
  exact Hold.one ⟨w,_,hw,hy,fun eq => no (voteN_true.mp (eq.trans yes)).1,
    (same.restrict (List.subset_append_left _ _)).trans fixed,fixed,
    (same.restrict (List.subset_append_right _ _)).trans known,known⟩

theorem finish (nd : Q.Nodup) (out : ∀ i ∈ Q, i ∉ V) (hist : Replay W [a,t,b] z Q r) :
    Finish c R (voteN c 3 3 u v) V (C.length + 1) Q r x y := by
  have e := q.pair
  constructor
  · obtain ⟨hx,no⟩ := q.split.dark e.hx q.mass_x e.cut (fun _ => q.away) (hist.rebase x).written
    obtain ⟨hy,yes⟩ := q.passing hist
    exact ⟨_,_,hx,hy,fun eq => no (voteN_true.mp (eq.trans yes)).1,
      mix_fixed q.outside _ _,mix_fixed q.outside _ _,
      mix_agree out (fun i h => (e.off i h).1) hist.written.2,
      mix_agree out (fun i h => (e.off i h).2) hist.written.2⟩
  intro short
  obtain ⟨P,F,tr,vals,off⟩ := hist
  by_cases early : P.length ≤ 1
  · left
    obtain ⟨w,hw,same⟩ := tr.change q.split.wd vals off
      (show W.length = [a,t+1,b-1].length from q.split.lw) (first_same a early)
    have eq := (mix_agree out (x := x) (fun i h => (e.off i h).1) hw.written.2).trans same
    have more := Hold.rule (n := C.length + 1) (replay_step q.split.wd) nd
      (hw.rebase x) (fun _ _ _ h size => q.after_shift h (by omega))
    intro tree d good
    exact more tree d fun k hk kv kq => good k hk kv (kq.trans eq)
  · right
    have := tr.size q.split.wd
    have := q.size
    rw [show C.length + 1 - Q.length = 1 by omega]
    exact q.commit_pass ⟨P,F,tr,vals,off⟩ out (tr.full q.split.wd (by omega))
      (by omega) (by omega)

end Trial

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

theorem split_with_list (roles : Roles A α t B C) (l : Layout c R v p L A W α t z)
    (split : Split c v W t a b) (mass : (W.map z).sum = a + t + b)
    (size : ordinary E A W ≠ [] ∨ B = []) : False := by
  obtain ⟨j,hj,base,game⟩ := n.play s roles l (G := ordinary E A W) (rest_nd s.nd _)
    (fun _ h => (mem_ordinary.mp h).1) (fun _ h => (mem_ordinary.mp h).2.1) size
  obtain ⟨r,start⟩ := replay_start z n.wd (show W.length = [a,t,b].length from n.lw)
  have len := roles.lengths n.la
  have le := play_cost (extra := C.length + 1) s.ok game (replay_step n.wd) start
    (fun Q w nd out hist x y h => by
      obtain ⟨g,D,e⟩ := h
      have trial : Trial c z R u v W (j :: pool p B (ordinary E A W)) C t a b x y g D :=
        ⟨e,split,mass,roles.cn n.ad,by omega,fun _ => n.inactive_w s roles hj,
          fun _ hw hc => n.wa hw (roles.ca hc)⟩
      exact trial.finish nd out hist)
  have := roles.count s n.toShape
  rw [List.length_cons] at le
  omega

end Normal

#print axioms Normal.split_with_list

end Transfers.Triple
