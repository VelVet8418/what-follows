import TriOriginUnit

/-!
# The unit exception

If an external companion is present, the whole witness budget is needed
for it. Transfer the hidden tail unit, or a unit from the only fixed
companion if that tail entry was observed.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

private theorem positions (one : t = 1) (hx : Feasible c R x) (fixed : Agree C x z)
    (gc : g ∉ C) (xg : x g = z p + 1) (small : ∀ i, i ≠ g → i ∉ C → x i ≤ 1) :
    ∃ X, One.Cut x 3 t (u + 1) X ∧ g ∈ X ∧ C ⊆ X := by
  let V := rest (List.finRange m) (g :: C)
  have nd := List.nodup_cons.mpr ⟨gc,o.cd⟩
  have count : total x = x g + (C.map z).sum + (V.map x).sum := by
    rw [total, block_sum (List.nodup_finRange m) nd (fun {_} _ => List.mem_finRange _),
      List.map_cons, List.sum_cons, List.map_congr_left fixed]
  let U := V.filter (fun i => decide (0 < x i))
  have nu : U.Nodup := List.filter_sublist.nodup (rest_nd (List.nodup_finRange _) _)
  have sub : U ⊆ V := List.filter_sublist.subset
  have clear (i) (hi : i ∈ U) : i ≠ g ∧ i ∉ C := by
    simpa only [List.mem_cons, not_or] using (mem_rest.mp (sub hi)).2
  have flat (i) (hi : i ∈ U) : x i = t := by
    have pos := of_decide_eq_true (List.mem_filter.mp hi).2
    have := small i (clear i hi).1 (clear i hi).2
    omega
  have mass : (V.map x).sum = U.length := by
    have zero (i) (hi : i ∈ rest V U) : x i = 0 := by
      obtain ⟨iv, iu⟩ := mem_rest.mp hi
      exact Nat.eq_zero_of_not_pos (fun hit => iu (List.mem_filter.mpr ⟨iv,decide_eq_true hit⟩))
    have nv : V.Nodup := rest_nd (List.nodup_finRange _) _
    rw [block_sum nv nu sub, sum_const x flat, zero_sum zero, one, Nat.mul_one, Nat.add_zero]
  have len : D.length ≤ U.length := by
    have eq := o.total_eq
    rw [one,Nat.mul_one] at eq
    have := hx.2
    omega
  have sf : U.take D.length ⊆ U := (List.take_sublist ..).subset
  have cut := o.peak xg gc fixed ((List.take_sublist D.length U).nodup nu)
    (by rw [List.length_take,Nat.min_eq_left len]) (fun h => (clear g (sf h)).1 rfl)
    (fun i h => (clear i (sf h)).2) (fun i h => flat i (sf h))
    (fun i ig ic _ => by rw [one]; exact small i ig ic)
  exact ⟨_,cut,List.mem_cons_self,fun {_} h => List.mem_cons_of_mem _ (List.mem_append_left _ h)⟩

private theorem put_unit (one : t = 1) (hx : Feasible c R x) (fixed : Agree C x z)
    (hw : h ∈ W) (hq : h ∉ Q) (zero : x h = 0) (sum : (W.map x).sum = K c v W)
    (miss : a ∉ W) (aq : a ∉ Q) (pos : 0 < x a)
    (valid : a ∉ C ∨ ∀ i ∈ C, z i ≤ t) : Delta.Change c R u v Q x := by
  have ah : a ≠ h := fun e => miss (e.symm ▸ hw)
  obtain ⟨y, hy, tr⟩ := Batch.move_unit hx ah pos (by rw [zero]; exact o.setup.pos h)
  have over : (W.map y).sum = K c v W + 1 := by
    have delta := move_sum o.norm.wd tr
    rw [ite_eq_right miss, ite_eq_left hw, sum] at delta
    omega
  have flat (i) (hi : i ∈ W) : y i ≤ 1 := by
    by_cases ih : i = h
    · rw [ih,tr.gain,zero]; exact Nat.le_refl _
    rw [← tr.off i (fun e => miss (e ▸ hi)) ih]
    have := Batch.cell_le_mass x hi
    have := o.k_le
    omega
  have keep : Agree C y z ∨ ∀ i ∈ C, z i ≤ t := by
    rcases valid with ac | small
    · exact .inl ((Batch.transfer_agree tr ac (o.wc hw)).symm.trans fixed)
    · exact .inr small
  have fail := o.reject_unit hy keep flat over
  exact ⟨y,hy,fun yes => fail (voteN_true.mp yes).2,(Batch.transfer_agree tr aq hq).symm⟩

private theorem price (pos : 0 < D.length) (one : t = 1) : D.length + J R u ≤ K c v W := by
  apply Nat.le_of_not_gt
  intro more
  let k := D.length + J R u - K c v W - 1
  let n := (p :: ordinary E C W).length - 2
  let S := List.replicate k 1 ++ List.replicate (n - k) 0
  have count := o.count
  have len := o.length
  have := o.setup.three
  have := o.jk
  have kn : k ≤ n := by unfold k n; omega
  have fit (a) (ha : a ∈ S) : a ≤ t := by
    rcases List.mem_append.mp ha with h | h <;> rw [(List.mem_replicate.mp h).2] <;> omega
  let r : Row m := fun i => if i = j then 1 else 0
  have rj : r j = 1 := by simp [r]
  have mass : (L.map r).sum = 1 :=
    (singleton_sum o.donor o.setup.ld (fun i _ ij => by simp [r,ij])).trans rj
  apply o.play pos 0 (K c v W) S r _ fit (by omega) (Nat.le_refl _)
  · intro i _
    have := o.setup.pos i
    unfold r
    split <;> omega
  · rw [mass, one, Nat.mul_one]
    simp only [S,List.sum_append,List.sum_replicate_nat,Nat.mul_one,Nat.mul_zero]
    unfold k at *
    omega
  · intro Q x g short reply
    have sum : (W.map x).sum = K c v W := by simpa using reply.stamp.written.1.sum_nat
    have gc := o.blocks.mc g reply.gm
    have small (i) (ig : i ≠ g) (ic : i ∉ C) : x i ≤ 1 := by
      rcases o.cover i with hm | hc | hw | hl
      · have hit := reply.main.mem_iff.mp
          (List.mem_map_of_mem (o.blocks.md.mem_erase_iff.mpr ⟨ig,hm⟩))
        rcases List.mem_append.mp hit with hs | hz
        · exact one ▸ fit _ hs
        rw [List.mem_singleton.mp hz]; omega
      · exact False.elim (ic hc)
      · have := Batch.cell_le_mass x hw
        have := o.k_le
        omega
      · rw [reply.tail i hl]
        unfold r
        split <;> omega
    obtain ⟨X,cut,gx,cx⟩ := o.positions one reply.hx reply.fixed gc reply.xg small
    refine ⟨X,cut,gx,?_⟩
    intro paid h hw hq zero
    by_cases jq : j ∈ Q
    · have jm : j ∉ p :: ordinary E C W := fun e => o.blocks.ml j e o.donor
      have nd := List.nodup_cons.mpr ⟨jm,o.blocks.md⟩
      have sub : j :: (p :: ordinary E C W) ⊆ Q := fun {_} hit =>
        (List.mem_cons.mp hit).elim (fun eq => eq.symm ▸ jq) (fun e => paid e)
      have cnt := nd.length_le_of_subset sub
      rw [List.length_cons] at cnt
      have single : C.length = 1 := by omega
      obtain ⟨a, ac⟩ := List.length_eq_one_iff.mp single
      have hit : a ∈ C := by rw [ac]; exact List.mem_cons_self
      have aq : a ∉ Q := by
        obtain ⟨b,hb,bq⟩ := o.full_miss pos short paid
          (show [j,a].Nodup by simp [show j ≠ a from fun e => o.cl hit (e ▸ o.donor)])
          rfl (by intro i hi; simp at hi; rcases hi with rfl | rfl
                  · exact jm
                  · exact fun e => o.blocks.mc _ e hit)
        simpa [show b = a by simpa [show b ≠ j from fun e => bq (e.symm ▸ jq)] using hb] using bq
      have ax := cx hit
      have high := cut.high _ ax
      by_cases big : t < x a
      · have out : h ∉ X := fun e => by have := cut.high _ e; omega
        obtain ⟨y,hy,no,same⟩ := One.restore reply.hx cut ax big out (by omega)
          (by rw [one]; exact o.setup.pos h) aq hq
        exact ⟨y,hy,fun yes => no (voteN_true.mp yes).1,same⟩
      apply o.put_unit one reply.hx reply.fixed hw hq zero sum (o.cw a hit) aq (by omega)
      right
      intro i hi
      rw [ac] at hi
      rw [List.mem_singleton.mp hi, ← reply.fixed a hit]
      omega
    · have xj := (reply.tail j o.donor).trans rj
      exact o.put_unit one reply.hx reply.fixed hw hq zero sum (fun hit => o.wl hit o.donor)
        jq (by omega) (.inl (fun hit => o.cl hit o.donor))
  · simp only [S,List.length_append,List.length_replicate]
    unfold n at *
    omega

theorem exception (pos : 0 < D.length) :
    D.length = 1 ∧ t = 1 ∧ J R u = 0 ∧ K c v W = 1 := by
  have := o.unit pos
  have := o.price pos this
  have := o.k_le
  omega

#print axioms exception

end Transfers.Triple.Origin
