import TriOriginTop
import TriReserveLast
import TriDeltaMove

/-!
# Reserving the original recipient value plus one

N is the pool consisting of p and the positions of E outside C and W.
The last two replies on the pool are a small entry and z p + 1. On W
only its first query can receive a nonzero answer.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

structure Reply (c z x r : Row m) (R t k : Nat) (p g : Fin m)
    (M C W L Q : List (Fin m)) (S : List Nat) : Prop where
  hx : Feasible c R x
  gm : g ∈ M
  xg : x g = z p + 1
  main : ((M.erase g).map x).Perm S
  fixed : Agree C x z
  tail : Agree L x r
  stamp : Replay W [k,0,0] x Q x

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem room (hm : i ∈ p :: ordinary E C W) : z p + 1 ≤ c i := by
  rcases List.mem_cons.mp hm with rfl | hit
  · exact o.jump.room
  exact o.high (mem_ordinary.mp hit).1

theorem full_miss (pos : 0 < D.length) (short : Q.length ≤ d) (all : p :: ordinary E C W ⊆ Q)
    (pair : U.Nodup) (two : U.length = 2) (sep : ∀ k ∈ U, k ∉ p :: ordinary E C W) :
    ∃ i ∈ U, i ∉ Q := by
  apply Classical.byContradiction
  intro none
  have sub : U ++ (p :: ordinary E C W) ⊆ Q := fun {_} h => (List.mem_append.mp h).elim
    (fun hit => Decidable.byContradiction (fun miss => none ⟨_,hit,miss⟩)) (fun hit => all hit)
  have size := (append_nd pair o.blocks.md sep).length_le_of_subset sub
  rw [List.length_append] at size
  have := o.length
  have := o.count
  omega

theorem play (pos : 0 < D.length) (q k : Nat) (S : List Nat) (r : Row m)
    (size : (p :: ordinary E C W).length = S.length + 2)
    (fit : ∀ i ∈ S, i ≤ t) (last : q < t) (cost : k ≤ K c v W)
    (tail : ∀ i ∈ L, r i ≤ c i)
    (mass : S.sum + q + k + (L.map r).sum = D.length * t + J R u)
    (finish : ∀ (Q : List (Fin m)) (x : Row m) (g : Fin m), Q.length ≤ d →
      Reply c z x r R t k p g (p :: ordinary E C W) C W L Q (S ++ [q]) →
      ∃ X, One.Cut x 3 t (u + 1) X ∧ g ∈ X ∧
        (p :: ordinary E C W ⊆ Q → ∀ h ∈ W, h ∉ Q → x h = 0 → Delta.Change c R u v Q x)) :
    False := by
  let M := p :: ordinary E C W
  let base := mix L z r
  let T := (S ++ [q]) ++ [z p + 1]
  let play := Overlay W (Replay W [k,0,0] z) (Replay M T base)
  have b := o.blocks
  obtain ⟨x, hx⟩ := replay_start (S := [k,0,0]) z b.wd o.norm.lw
  obtain ⟨y, hy⟩ := replay_start (S := T) base b.md (by simp [T, size])
  have step : Extends play := Extends.overlay W (replay_step b.wd) (replay_step b.md)
  have start : play [] (mix W y x) := ⟨x, y, hx, hy, rfl⟩
  apply obstruction o.setup.ok step start
  rintro Q _ nd ⟨a, y, ⟨Pw, Fw, tw, wvals, _⟩, ⟨P, F, tr, vals, off⟩, rfl⟩ short
  let x := mix W y a
  have order : (P ++ F).map x = T := by
    rw [List.map_congr_left (g := y) (fun i hi => mix_off y a (b.mw i (tr.perm.subset hi)))]
    exact vals
  have stamp : Replay W [k,0,0] x Q x := by
    refine ⟨Pw,Fw,tw,?_,fun _ _ => rfl⟩
    rw [List.map_congr_left (g := a) (fun i hi => mix_in y a (tw.perm.subset hi)), wvals]
  have fixed : Agree C x z := fun i hi =>
    (mix_off y a (b.cw i hi)).trans ((off i (fun hm => b.mc i hm hi)).trans (mix_off _ _ (o.cl hi)))
  have lval : Agree L x r := fun i hi =>
    (mix_off y a (fun hit => o.wl hit hi)).trans ((off i (fun hm => b.ml i hm hi)).trans
      (mix_in _ _ hi))
  have wsum : (W.map x).sum = k := by simpa using stamp.written.1.sum_nat
  have low := o.jump.low
  have fitM (i) (hi : i ∈ M) : x i ≤ c i := by
    apply Nat.le_trans _ (o.room hi)
    have member := (tr.values order).mem_iff.mp (List.mem_map_of_mem hi)
    simp only [T, List.mem_append, List.mem_singleton] at member
    rcases member with (hit | eq) | eq
    · have := fit _ hit
      omega
    · omega
    · omega
  have all (i) : i ∈ M ∨ i ∈ C ∨ i ∈ W ∨ i ∈ L := by
    simpa only [List.mem_append, or_assoc] using o.order.mem_iff.mpr (List.mem_finRange i)
  have feasible : Feasible c R x := by
    constructor
    · intro i
      rcases all i with hm | hc | hw | hl
      · exact fitM i hm
      · rw [fixed i hc]; exact o.hz.1 _
      · have := Batch.cell_le_mass x hw
        have := o.k_le
        have := o.high (o.norm.we hw)
        omega
      · rw [lval i hl]; exact tail _ hl
    · have sum : (M.map x).sum = S.sum + q + (z p + 1) := by
        rw [(tr.values order).sum_nat]
        simp [T, Nat.add_assoc]
      rw [total, ← (o.order.map x).sum_nat]
      simp only [List.map_append, List.sum_append]
      rw [sum, List.map_congr_left fixed, wsum, List.map_congr_left lval]
      have := o.total_eq
      omega
  obtain ⟨g, U, perm, pre, xg, force⟩ := tr.last order
  have gm := perm.mem_iff.mp List.mem_cons_self
  have rest : ((M.erase g).map x).Perm (S ++ [q]) := by
    have perm' := perm.trans (List.perm_cons_erase gm)
    rw [← pre]
    exact perm'.cons_inv.symm.map x
  obtain ⟨X, cut, gx, full⟩ := finish Q x g short ⟨feasible, gm, xg, rest, fixed, lval, stamp⟩
  have yes : voteN c 3 3 u v x = true := voteN_true.mpr
    ⟨cut.passes, W, b.wd, o.norm.lw, (witness_iff feasible o.norm.v_lt).mpr (by omega)⟩
  have flip : Delta.Change c R u v Q x := by
    have drops (h) (hq : h ∉ Q) (lt : x h < t) (room : t ≤ c h) (free : g ∉ Q) :
        Delta.Change c R u v Q x := by
      have out : h ∉ X := fun hit => Nat.not_le_of_gt lt (cut.high h hit)
      obtain ⟨v', hv', no, same⟩ := One.restore feasible cut gx (by omega) out lt room free hq
      exact ⟨v', hv', fun eq => no (voteN_true.mp eq).1, same⟩
    by_cases seen : W ⊆ Q
    · have paid := Delta.bill tr b.md b.wd b.mw seen
      have := o.norm.lw
      have := o.count
      have := o.length
      have gt : P.length ≤ S.length := by omega
      have free : g ∉ Q := by
        intro hit
        have sub := force hit
        have sub' : M ++ W ⊆ Q := fun {_} e => (List.mem_append.mp e).elim
          (fun h => sub h) (fun h => seen h)
        have := (append_nd b.md b.wd b.mw).length_le_of_subset sub'
        rw [List.length_append] at this
        omega
      have eq := (Trace.pieces order).2
      have hq : q ∈ F.map x := by
        rw [eq]
        simp only [T, List.append_assoc]
        rw [List.drop_append_of_le_length gt]
        simp
      obtain ⟨h, hf, val⟩ := List.mem_map.mp hq
      have := o.room (tr.hidden hf)
      exact drops h (tr.free h hf) (by omega) (by omega) free
    obtain ⟨h,hw,hq,zero⟩ := Delta.hidden_zero stamp seen
    by_cases known : g ∈ Q
    · exact full (force known) h hw hq zero
    have := o.high (o.norm.we hw)
    have := o.norm.pos
    exact drops h hq (by omega) (by omega) known
  obtain ⟨v', hv', no, same⟩ := flip
  exact ⟨x,v',feasible,hv',fun eq => no (eq.symm.trans yes),fun _ _ => rfl,same⟩

#print axioms play

end Transfers.Triple.Origin
