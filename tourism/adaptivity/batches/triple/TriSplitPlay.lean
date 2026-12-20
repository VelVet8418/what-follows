import TriSplit

/-!
# Continuing after a commitment to failure

Once two witness positions have been asked, the second holds t+1.
Both large companions are still hidden, as is the last witness entry.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

structure Trial (c z : Row m) (R : Nat) (u v : Int) (W V C : List (Fin m))
    (t a b : Nat) (x y : Row m) (g : Fin m) (D : List (Fin m)) : Prop where
  pair : Pair c R u t V C z x y g D
  split : Split c v W t a b
  mass : (W.map z).sum = a + t + b
  cn : C.Nodup
  size : C.length ≤ 2
  outside : ∀ i ∈ W, i ∉ V
  sep : ∀ i ∈ W, i ∉ C

namespace Trial
variable (q : Trial c z R u v W V C t a b x y g D)
include q

theorem away (hi : i ∈ W) : i ∉ g :: D := q.pair.away (q.outside i hi) (q.sep i hi)

theorem mass_x : (W.map x).sum = a + t + b := by
  rw [List.map_congr_left (g := z) (fun k hk => (q.pair.off k (q.outside k hk)).1),q.mass]

theorem mass_y : (W.map y).sum = a + t + b := by
  rw [List.map_congr_left (g := z) (fun k hk => (q.pair.off k (q.outside k hk)).2),q.mass]

theorem late (tr : Trace Q W P F) (vals : (P ++ F).map r = [a,t+1,b-1])
    (lo : 2 ≤ P.length) (hi : Q.length ≤ C.length) :
    ∃ i ∈ C, i ∉ Q ∧ ∃ j ∈ W, j ∈ Q ∧ r j = t + 1 ∧
      ∃ k ∈ W, k ∉ Q ∧ r k < t + 1 := by
  have := tr.size q.split.wd
  have := q.size
  have len : P.length = 2 := by omega
  have paid := tr.full q.split.wd (by omega)
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil C (List.length_pos_iff.mp (by omega))
  obtain ⟨asked,free⟩ := Trace.pieces vals
  rw [len] at asked free
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp
    (show t+1 ∈ P.map r by rw [asked]; simp)
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp
    (show b-1 ∈ F.map r by rw [free]; simp)
  have := q.split.sb
  exact ⟨i,hi,fun e => q.sep i (paid e) hi,j,tr.inside hj,tr.asked hj,ej,
    k,tr.hidden hk,tr.free k hk,by omega⟩

theorem shift_agrees (wr : Written W x r [a,t+1,b-1]) : Agree V r x :=
  fun i hi => wr.2 i (fun hw => q.outside i hw hi)

theorem after_shift (hist : Replay W [a,t+1,b-1] x Q r) (hi : Q.length ≤ C.length) :
    Rival c R (voteN c 3 3 u v) V x Q r := by
  have e := q.pair
  have wr := hist.written
  have agrees := q.shift_agrees wr
  obtain ⟨hr,yes⟩ := q.split.shift e.hx q.mass_x e.cut (fun _ => q.away) e.xg wr
  obtain ⟨P,F,tr,vals,off⟩ := hist
  by_cases early : P.length ≤ 1
  · obtain ⟨w,hw,same⟩ := tr.change q.split.wd vals off
      (show W.length = [a,t,b].length from q.split.lw) (first_same a early)
    obtain ⟨feas,no⟩ := q.split.dark e.hx q.mass_x e.cut (fun _ => q.away) hw.written
    exact ⟨w,r,feas,hr,fun eq => no (voteN_true.mp (eq.trans yes)).1,
      fun k hk => hw.written.2 k (fun h => q.outside k h hk),agrees,same,fun _ _ => rfl⟩
  obtain ⟨i,hc,ic,j,hj,jq,rj,k,hk,kq,rk⟩ := q.late tr vals (by omega) hi
  have live := List.ne_nil_of_mem hc
  have same_sub : D ⊆ C := by
    have := e.cut.len
    rw [List.length_cons] at this
    have := tr.size q.split.wd
    have := q.size
    exact (perm_subset q.cn (List.nodup_cons.mp e.cut.nd).2 e.sub (by omega)).symm.subset
  have xd (l) (hl : l ∈ D) : x l = y l := by
    have out := e.off l (e.fixed l (same_sub hl))
    exact out.1.trans out.2.symm
  have high := q.split.shifted_cut e.cut (fun _ => q.away) e.xg wr
    (fun l hl => (xd l hl).symm ▸ e.balanced live l hl) hj rj
  have kd : k ∉ j :: D := by
    have kj : k ≠ j := fun eq => kq (eq.symm ▸ jq)
    have := q.away hk
    simp only [List.mem_cons, not_or] at this ⊢
    exact ⟨kj,this.2⟩
  have ri : t + 1 < r i := by
    rw [wr.2 i (fun h => q.sep i h hc), xd i (e.sub hc)]
    exact e.big i hc
  obtain ⟨w,hw,no,same⟩ := One.restore (Q := V ++ Q) hr high
    (List.mem_cons_of_mem _ (e.sub hc)) ri kd rk (q.split.room k hk)
    (by simp [e.fixed i hc,ic]) (by simp [q.outside k hk,kq])
  exact ⟨w,r,hw,hr,fun eq => no (voteN_true.mp (eq.trans yes)).1,
    (same.restrict (List.subset_append_left _ _)).trans agrees,agrees,
    same.restrict (List.subset_append_right _ _),fun _ _ => rfl⟩

end Trial

#print axioms Trial.after_shift

end Transfers.Triple
