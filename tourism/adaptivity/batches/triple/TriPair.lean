import TriZone
import TriCharge

/-!
# The two completions of the pool rule

At the failing endpoint g holds exactly t. At the passing endpoint it
holds t+1. The fixed large companions stay in the peak at both ends.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}

structure Pair (c : Row m) (R : Nat) (u : Int) (t : Nat) (V C : List (Fin m))
    (z x y : Row m) (g : Fin m) (D : List (Fin m)) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  cut : One.Cut x 3 t u (g :: D)
  raised : One.Cut y 3 t (u + 1) (g :: D)
  xg : x g = t
  yg : y g = t + 1
  mg : g ∈ V
  sub : C ⊆ D
  cover : ∀ i ∈ D, i ∈ V ∨ i ∈ C
  fixed : ∀ i ∈ C, i ∉ V
  big : ∀ i ∈ C, t + 1 < y i
  balanced : C ≠ [] → ∀ i ∈ D, t + 1 ≤ y i
  movable : ∀ i, i ∉ C → y i ≤ t + 1
  off : ∀ i, i ∉ V → x i = z i ∧ y i = z i

namespace Pair
variable (e : Pair c R u t V C z x y g D)
include e

theorem away (hv : i ∉ V) (hc : i ∉ C) : i ∉ g :: D :=
  fun h => (List.mem_cons.mp h).elim (fun eq => hv (eq ▸ e.mg))
    (fun hi => (e.cover i hi).elim hv hc)

theorem high_cut (hc : C ≠ []) : One.Cut y 3 (t + 1) (u + 1) (g :: D) :=
  ⟨e.raised.nd, e.raised.len, e.raised.cap, by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hd
    · exact Nat.le_of_eq e.yg.symm
    · exact e.balanced hc i hd,
    fun i hi => Nat.le_trans (e.raised.low i hi) (Nat.le_succ t)⟩

theorem flip (second : AboveN (other c y) 3 v) :
    voteN c 3 3 u v x ≠ voteN c 3 3 u v y :=
  fun eq => e.cut.fails (voteN_true.mp
    (eq.trans (voteN_true.mpr ⟨e.raised.passes,second⟩))).1

theorem high_reserve (second : AboveN (other c y) 3 v)
    (nd : C.Nodup) (nw : W.Nodup) (size : C.length ≤ W.length)
    (outside : ∀ i ∈ W, i ∉ V) (sep : ∀ i ∈ W, i ∉ C)
    (small : ∀ i ∈ W, y i ≤ t) (room : ∀ i ∈ W, t + 1 ≤ c i) :
    Reserve c R (voteN c 3 3 u v) V C.length x y := by
  have yes : voteN c 3 3 u v y = true := voteN_true.mpr ⟨e.raised.passes,second⟩
  refine ⟨e.hx,e.hy,e.flip second,?_⟩
  intro Q short
  obtain ⟨a,ha,ma⟩ := untouched nd short
  obtain ⟨b,hb,mb⟩ := untouched nw (Nat.lt_of_lt_of_le short size)
  have high := e.high_cut (List.ne_nil_of_mem ha)
  have off := e.away (outside b hb) (sep b hb)
  obtain ⟨w,hw,no,same⟩ := One.restore (Q := V ++ Q) e.hy high
    (List.mem_cons_of_mem _ (e.sub ha)) (e.big a ha) off (Nat.lt_succ_of_le (small b hb))
    (room b hb) (by simp [e.fixed a ha,ma]) (by simp [outside b hb,mb])
  exact ⟨w,hw,fun eq => no (voteN_true.mp (eq.trans yes)).1,
    same.restrict (List.subset_append_left _ _), same.restrict (List.subset_append_right _ _)⟩

end Pair

theorem change_play {P T : Row m → Row m → Prop}
    (game : Plays V z P) (map : ∀ x y, P x y → T x y) : Plays V z T := by
  induction game with
  | last done =>
    obtain ⟨x,y,h,a⟩ := done
    exact .last ⟨x,y,map x y h,a⟩
  | step nd ne ans _ ih => exact .step nd ne ans (fun i hi => ih i hi map)

namespace Shape
variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L)
  (r : Roles A α t B C)
include n s r

theorem play (l : Layout c R v p L A W α t z)
    (nd : G.Nodup) (ge : G ⊆ E) (ga : ∀ i ∈ G, i ∉ A) (size : G ≠ [] ∨ B = []) :
    ∃ j ∈ L, ∃ base, Plays (j :: pool p B G) base
      (fun x y => ∃ g D, Pair c R u t (j :: pool p B G) C z x y g D) := by
  obtain ⟨j,hj,base,hz,tr,cross,zp,eq⟩ := n.fail_row s l
  have za : Agree A base α := fun i hi => (eq i (n.ae hi)).trans (l.xa i hi)
  have poolOK := n.ready s r hj nd ge ga za
  refine ⟨j,hj,base,?_⟩
  apply change_play (Jump.marked_rule hz cross poolOK size)
  rintro x y ⟨g,f,D,e,_⟩
  have yvals := e.yvals
  rw [List.map_congr_left za] at yvals
  have yc : Agree C y α := fun i hi =>
    (e.off i (poolOK.fixed i hi)).2.trans (za i (r.ca hi))
  have sub : C ⊆ D := fun _ h => e.fixed _ h
  refine ⟨g,D,e.hx,e.hy,e.cut,e.raised,e.xg.trans zp,
    e.yg.trans (congrArg (· + 1) zp),e.gf.1,sub,e.inside,poolOK.fixed,
    fun i hi => (yc i hi).symm ▸ r.large i hi,fun ne _ hi => r.keep_large ne yvals hi,?_,?_⟩
  · intro i hi
    by_cases ig : i = g
    · rw [ig,e.yg,zp]; exact Nat.le_refl _
    by_cases id : i ∈ D
    · exact r.keep_small n.ad (List.nodup_cons.mp e.raised.nd).2 sub yc yvals id hi
    exact Nat.le_trans (e.raised.low i (by simp [ig,id])) (Nat.le_succ _)
  · intro i hi
    have ip : i ≠ p := fun eq => hi (by simp [pool,eq])
    have ij : i ≠ j := fun eq => hi (by simp [eq])
    have := tr.off i ip ij
    exact ⟨(e.off i hi).1.trans this.symm, (e.off i hi).2.trans this.symm⟩

end Shape

#print axioms Shape.play
#print axioms Pair.high_reserve

end Transfers.Triple
