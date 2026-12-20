import TriOrigin

/-!
# Capacity gaps outside the fixed companions

Only companions strictly above the separating value must be retained.
This gives the same strict gap for a fixed companion at the minimum,
including the special unit case.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

private theorem arrange (nd : Y.Nodup) (len : Y.length = 3) (ye : Y ⊆ E)
    (fy : ∀ i ∈ C, t < z i → i ∉ Y) :
    ∃ X β, Shape c u E p X Y β t := by
  let F := A.filter (fun i => decide (t < z i))
  have sub : F ⊆ A := List.filter_sublist.subset
  have nf : F.Nodup := List.filter_sublist.nodup o.jump.nd
  have fc : F ⊆ C := by
    intro i hi
    have high : t < z i := of_decide_eq_true (List.mem_filter.mp hi).2
    exact (List.mem_append.mp (o.split.mem_iff.mpr (sub hi))).resolve_right
      (fun h => Nat.ne_of_gt high (o.zd h))
  have sep (i) (hi : i ∈ F) : i ∉ Y := fy i (fc hi) (of_decide_eq_true (List.mem_filter.mp hi).2)
  have clean := append_nd nf nd sep
  have fe : F ⊆ E := fun {_} h => o.ce (fc h)
  have inc : F ++ Y ⊆ E := fun {_} h => (List.mem_append.mp h).elim
    (fun hit => fe hit) (fun hit => ye hit)
  have lr := rest_len o.setup.nd clean inc
  rw [List.length_append, len] at lr
  let m₀ := (rest A F).length
  have cnt : F.length + m₀ = 2 := by
    have := rest_len o.jump.nd nf sub
    have := o.jump.len
    unfold m₀
    omega
  let U := (rest E (F ++ Y)).take m₀
  have us : U ⊆ rest E (F ++ Y) := (List.take_sublist ..).subset
  have nu : U.Nodup := (List.take_sublist ..).nodup (rest_nd o.setup.nd _)
  have lu : U.length = m₀ := by
    have := o.setup.five
    rw [List.length_take]
    omega
  have outside (i) (hi : i ∈ U) : i ∈ E ∧ i ∉ F ∧ i ∉ Y := by
    simpa only [mem_rest, List.mem_append, not_or] using us hi
  have nx := append_nd nf nu (fun i hi h => (outside i h).2.1 hi)
  have lx : (F ++ U).length = 2 := by rw [List.length_append, lu, cnt]
  have xe : F ++ U ⊆ E := fun {_} h => (List.mem_append.mp h).elim
    (fun hit => fe hit) (fun hit => (outside _ hit).1)
  have xy (i) (hi : i ∈ F ++ U) : i ∉ Y :=
    (List.mem_append.mp hi).elim (sep i) (fun hit => (outside i hit).2.2)
  have flat (i) (hi : i ∈ rest A F) : z i = t := by
    obtain ⟨ia, miss⟩ := mem_rest.mp hi
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt =>
      miss (List.mem_filter.mpr ⟨ia, decide_eq_true gt⟩))) (o.jump.high i ia)
  have eq : (A.map z).sum = (F.map z).sum + m₀ * t := by
    rw [block_sum o.jump.nd nf sub, sum_const z flat]
  let mass := (A.map z).sum + z p - t
  have low := o.jump.low
  have lower : ((F ++ U).map (fun _ => t)).sum ≤ mass := by
    rw [List.map_const', List.sum_replicate_nat, lx]
    have le := mass_sum_le (U := A) (x := fun _ => t) (y := z) o.jump.high
    rw [List.map_const', List.sum_replicate_nat] at le
    have := o.jump.len
    rw [show A.length = 2 by omega] at le
    unfold mass
    omega
  have upper : mass ≤ ((F ++ U).map c).sum := by
    have large := mass_sum_le (U := U) (x := fun _ => z p + 1) (y := c)
      (fun i hi => o.high (outside i hi).1)
    rw [List.map_const', List.sum_replicate_nat, lu] at large
    have cap := mass_sum_le (U := F) (x := z) (y := c) (fun i _ => o.hz.1 i)
    have le : m₀ * t + z p ≤ m₀ * (z p + 1) + t := by
      by_cases zero : m₀ = 0
      · obtain ⟨i, hi, att⟩ := List.mem_map.mp o.jump.att
        rcases List.mem_cons.mp hi with rfl | ia
        · rw [zero]; omega
        have miss : i ∉ F := fun hit =>
          Nat.ne_of_gt (of_decide_eq_true (List.mem_filter.mp hit).2) att
        have pos : 0 < m₀ := List.length_pos_of_mem (mem_rest.mpr ⟨ia, miss⟩)
        omega
      rcases (show m₀ = 1 ∨ m₀ = 2 by omega) with e | e <;> rw [e] <;> omega
    rw [List.map_append, List.sum_append]
    unfold mass
    omega
  obtain ⟨β, sum, fit, _⟩ := allocate_bounded nx z (fun _ => t) c mass
    (fun i hi => Nat.le_trans (Nat.le_succ_of_le low) (o.high (xe hi))) lower upper
  have := o.jump.cap
  unfold mass at sum
  exact ⟨F ++ U, β, nx, nd, lx, len, xe, ye, xy, o.norm.pos, fun i hi => (fit i hi).1,
    by omega, fun i hi => (fit i hi).2, Nat.le_trans (Nat.succ_le_succ low) o.jump.room⟩

theorem unique (nd : Y.Nodup) (len : Y.length = 3) (ye : Y ⊆ E)
    (fy : ∀ i ∈ C, t < z i → i ∉ Y)
    (big : v + (↑(reserve c R d u L t) : Int) < ↑(Y.map c).sum) : Y.Perm W := by
  obtain ⟨X, β, shape⟩ := o.arrange nd len ye fy
  have vc : v < (↑(Y.map c).sum : Int) := by omega
  apply o.laws.common o.norm (shape.normal o.setup _ vc _)
  · have := o.norm.j_eq o.setup
    have := o.norm.cap
    have := shape.cap
    omega
  · have bound := o.norm.reserve_le o.setup
    have := o.k_le
    have := k_exact vc
    unfold reserve at bound big
    omega

theorem gap_E (hw : h ∈ W) (ie : i ∈ E) (iw : i ∉ W) (small : i ∈ C → z i ≤ t) :
    c i + K c v W < c h + reserve c R d u L t := by
  have bound : (↑((i :: W.erase h).map c).sum : Int) ≤ v + ↑(reserve c R d u L t) := by
    apply Int.le_of_not_gt
    intro big
    have clean := List.nodup_cons.mpr
      ⟨fun hit => iw (List.mem_of_mem_erase hit), o.norm.wd.erase h⟩
    have len : (i :: W.erase h).length = 3 :=
      (List.perm_cons_erase hw).length_eq.symm.trans o.norm.lw
    have ye : i :: W.erase h ⊆ E := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hit
      · exact ie
      exact o.norm.we (List.mem_of_mem_erase hit)
    apply iw
    have perm := o.unique clean len ye (by
      intro k kc high hit
      rcases List.mem_cons.mp hit with rfl | rest
      · exact Nat.not_lt_of_ge (small kc) high
      exact o.cw _ kc (List.mem_of_mem_erase rest)) big
    exact perm.mem_iff.mp List.mem_cons_self
  have := swap_sum hw i c
  have := o.norm.k_eq
  omega

theorem gap (hw : h ∈ W) (iw : i ∉ W) (small : i ∈ C → z i ≤ t) :
    c i + K c v W < c h + reserve c R d u L t := by
  rcases o.setup.full i with he | rfl | hl
  · exact o.gap_E hw he iw small
  · exact o.laws.gap_p o.norm h hw
  · have := o.laws.gap_l o.norm h hw i hl
    omega

theorem larger (hw : h ∈ W) (iw : i ∉ W) (ic : i ∉ C) : c i < c h := by
  have := o.gap hw iw (fun h => False.elim (ic h))
  have := o.norm.reserve_le o.setup
  omega

theorem big_W (hw : h ∈ W) : K c v W < c h := by
  have := o.laws.gap_l o.norm h hw j o.donor
  omega

#print axioms unique
#print axioms gap

end Transfers.Triple.Origin
