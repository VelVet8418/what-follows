import TriOriginPlay

/-!
# An external companion forces the separating value to be one

Keep all external companion values and put at most t-1 residual units
on the penultimate pool entry. At most one unit remains. It fits at
the original tail donor, which was never a companion.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem peak (xg : x g = z p + 1) (gc : g ∉ C) (fixed : Agree C x z)
    (nd : F.Nodup) (size : F.length = D.length) (gf : g ∉ F)
    (sep : ∀ i ∈ F, i ∉ C) (flat : ∀ i ∈ F, x i = t)
    (low : ∀ i, i ≠ g → i ∉ C → i ∉ F → x i ≤ t) :
    One.Cut x 3 t (u + 1) (g :: (C ++ F)) := by
  have clean := append_nd o.cd nd (fun i hi f => sep i f hi)
  have len := o.length
  have high := o.jump.low
  refine ⟨List.nodup_cons.mpr ⟨by simp [gc,gf],clean⟩,
    by rw [List.length_cons,List.length_append,size,len],?_,?_,?_⟩
  · rw [List.map_cons, List.sum_cons, xg, List.map_append, List.sum_append,
      List.map_congr_left fixed, sum_const x flat, size]
    have := o.cap
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hit
    · omega
    rcases List.mem_append.mp hit with hc | hf
    · rw [fixed i hc]
      exact o.jump.high i (o.ca hc)
    · exact Nat.le_of_eq (flat i hf).symm
  · intro i hi
    simp only [List.mem_cons,List.mem_append,not_or] at hi
    exact low i hi.1 hi.2.1 hi.2.2

theorem cover (i : Fin m) : i ∈ p :: ordinary E C W ∨ i ∈ C ∨ i ∈ W ∨ i ∈ L := by
  simpa only [List.mem_append,or_assoc] using o.order.mem_iff.mpr (List.mem_finRange i)

private theorem external :
    ∃ F : List (Fin m), ∃ k, F.Nodup ∧ F ⊆ L ∧ j ∉ F ∧ (k = 0 ∨ k = 1) ∧
      k + F.length = D.length ∧ k * t ≤ K c v W ∧ (∀ i ∈ F, t ≤ c i) := by
  have free : j ∉ D := fun h => o.jump.mj (o.da h)
  have fit (i) (hi : i ∈ D) : t ≤ c i := Nat.le_trans (o.jump.high i (o.da hi)) (o.hz.1 i)
  by_cases hit : ∃ i ∈ D, i ∈ W
  · obtain ⟨i,hi,hw⟩ := hit
    have := o.zd hi
    have := Batch.cell_le_mass z hw
    have := o.zw
    have := o.k_le
    have sub : D.erase i ⊆ L := by
      intro a ha
      obtain ⟨ai,ad⟩ := o.dd.mem_erase_iff.mp ha
      apply (o.out a ad).resolve_left
      intro aw
      have le := Batch.cell_le_mass z (o.norm.wd.mem_erase_iff.mpr ⟨ai,aw⟩)
      have eq := Batch.list_mass z hw
      have := o.zd ad
      have := o.norm.pos
      omega
    refine ⟨D.erase i,1,o.dd.erase i,sub,fun h => free (List.mem_of_mem_erase h),
      .inr rfl,?_,by omega,fun a ha => fit a (List.mem_of_mem_erase ha)⟩
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  exact ⟨D,0,o.dd,fun {i} hi => (o.out i hi).resolve_left (fun hw => hit ⟨i,hi,hw⟩),
    free,.inl rfl,by omega,by omega,fit⟩

private theorem stamped (choices : k = 0 ∨ k = 1) (stamp : Replay W [k*t,0,0] x Q x) :
    ∃ U : List (Fin m), U.Nodup ∧ U ⊆ W ∧ U.length = k ∧
      (∀ i ∈ U, x i = t) ∧ ∀ i ∈ W, i ∉ U → x i = 0 := by
  have sum : (W.map x).sum = k * t := by simpa using stamp.written.1.sum_nat
  rcases choices with rfl | rfl
  · refine ⟨[],by simp,by simp,rfl,by simp,?_⟩
    intro i hi _
    have := Batch.cell_le_mass x hi
    omega
  obtain ⟨h,hw,xh⟩ := List.mem_map.mp (stamp.written.1.mem_iff.mpr List.mem_cons_self)
  rw [Nat.one_mul] at xh
  refine ⟨[h],by simp,by simpa using hw,rfl,by simpa using xh,?_⟩
  intro i hi miss
  have ih : i ≠ h := by simpa using miss
  have := Batch.cell_le_mass x (o.norm.wd.mem_erase_iff.mpr ⟨ih,hi⟩)
  rw [Batch.list_mass x hw] at sum
  omega

theorem unit (pos : 0 < D.length) : t = 1 := by
  have := o.norm.pos
  apply Decidable.byContradiction
  intro ne
  obtain ⟨F,k,nf,fl,jf,choice,size,kw,fit⟩ := o.external
  let q := min (J R u) (t - 1)
  let δ := J R u - q
  have lt : q < t := by unfold q; omega
  have small : δ ≤ 1 := by have := o.jt; unfold δ q; omega
  let r : Row m := fun i => if i = j then δ else if i ∈ F then t else 0
  have rf (i) (hi : i ∈ F) : r i = t := by
    have ij : i ≠ j := fun e => jf (e ▸ hi)
    simp [r,ij,hi]
  have ro (i) (hi : i ∉ F) : r i ≤ 1 := by simp only [r,ite_eq_right hi]; split <;> omega
  have total : (L.map r).sum = F.length * t + δ := by
    have mark : j ∈ rest L F := mem_rest.mpr ⟨o.donor,jf⟩
    have zero (i) (hi : i ∈ rest L F) (ij : i ≠ j) : r i = 0 := by
      simp [r,ij,(mem_rest.mp hi).2]
    rw [block_sum o.setup.ld nf fl, sum_const r rf, singleton_sum mark (rest_nd o.setup.ld _) zero]
    simp [r]
  let S := List.replicate ((p :: ordinary E C W).length - 2) 0
  have nil (b) (hb : b ∈ S) : b = 0 := (List.mem_replicate.mp hb).2
  apply o.play pos q (k*t) S r _ (fun i hi => by rw [nil i hi]; exact Nat.zero_le _)
    lt kw
  · intro i _
    by_cases hi : i ∈ F
    · rw [rf i hi]; exact fit i hi
    exact Nat.le_trans (ro i hi) (o.setup.pos i)
  · rw [total, ← size, Nat.add_mul]
    have zero : S.sum = 0 := by simp [S, List.sum_replicate_nat]
    unfold δ q at *
    omega
  · intro Q x g short reply
    obtain ⟨U,nu,uw,lu,xu,empty⟩ := o.stamped choice reply.stamp
    let Z := U ++ F
    have nd : Z.Nodup := append_nd nu nf (fun i hi h => o.wl (uw hi) (fl h))
    have lz : Z.length = D.length := by rw [List.length_append,lu,size]
    have out (i) (hi : i ∈ Z) : i ∉ p :: ordinary E C W := fun hit =>
      (List.mem_append.mp hi).elim (fun h => o.blocks.mw _ hit (uw h))
        (fun h => o.blocks.ml _ hit (fl h))
    have sep (i) (hi : i ∈ Z) : i ∉ C := fun hc =>
      (List.mem_append.mp hi).elim (fun h => o.cw _ hc (uw h)) (fun h => o.cl hc (fl h))
    have flat (i) (hi : i ∈ Z) : x i = t :=
      (List.mem_append.mp hi).elim (xu i) (fun h => (reply.tail i (fl h)).trans (rf i h))
    have low (i) (ig : i ≠ g) (ic : i ∉ C) (iz : i ∉ Z) : x i ≤ t - 1 := by
      rw [List.mem_append,not_or] at iz
      rcases o.cover i with hm | hc | hw | hl
      · have mem := reply.main.mem_iff.mp
          (List.mem_map_of_mem (o.blocks.md.mem_erase_iff.mpr ⟨ig,hm⟩))
        rcases List.mem_append.mp mem with h | h
        · rw [nil _ h]; exact Nat.zero_le _
        have := List.mem_singleton.mp h
        omega
      · exact False.elim (ic hc)
      · rw [empty i hw iz.1]; exact Nat.zero_le _
      · rw [reply.tail i hl]
        have := ro i iz.2
        omega
    have gc := o.blocks.mc _ reply.gm
    have gz : g ∉ Z := fun h => out g h reply.gm
    have cut := o.peak reply.xg gc reply.fixed nd lz gz sep flat
      (fun i ig ic iz => Nat.le_trans (low i ig ic iz) (Nat.sub_le _ _))
    refine ⟨_,cut,List.mem_cons_self,?_⟩
    intro all h hw hq xh
    have outX : h ∉ g :: (C ++ Z) := fun hit => by have := cut.high _ hit; omega
    have cut' : One.Cut x 3 (t - 1) (u + 1) (g :: (C ++ Z)) :=
      ⟨cut.nd,cut.len,cut.cap,fun i hi => Nat.le_trans (Nat.sub_le ..) (cut.high _ hi),by
        intro i miss
        simp only [List.mem_cons,List.mem_append,not_or] at miss
        exact low i miss.1 miss.2.1 miss.2.2⟩
    have pair := (List.nodup_cons.mp cut.nd).2
    have two : (C ++ Z).length = 2 := by rw [List.length_append,lz,o.length]
    obtain ⟨a,ha,aq⟩ := o.full_miss pos short all pair two (by
      intro i hi hm
      exact (List.mem_append.mp hi).elim (o.blocks.mc _ hm) (fun hit => out i hit hm))
    have ax := List.mem_cons_of_mem g ha
    have := cut.high _ ax
    have := o.high (o.norm.we hw)
    have := o.jump.low
    obtain ⟨y,hy,no,same⟩ := One.restore reply.hx cut' ax (by omega) outX (by omega)
      (by omega) aq hq
    exact ⟨y, hy, fun yes => no (voteN_true.mp yes).1, same⟩
  · have := o.count
    have := o.length
    have := o.setup.three
    rw [List.length_replicate]
    omega

#print axioms unit

end Transfers.Triple.Origin
