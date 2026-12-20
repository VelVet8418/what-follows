import TriDecideBase

/-!
# The boundary query decides the entire branch

Below the crossing a different second-row witness can work only at
d = 3. It replaces the omitted column by p. Its answers are all
observed, and the row sum forces enough mass at the omitted column.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

private theorem partition (none : D.length = 0) (three : d = 3) : (C ++ W).Perm E := by
  have sub : C ++ W ⊆ E := fun {_} hit =>
    (List.mem_append.mp hit).elim (fun h => o.ce h) (fun h => o.norm.we h)
  have := o.length
  exact perm_subset (append_nd o.cd o.norm.wd o.cw) o.setup.nd sub
    (by rw [List.length_append,o.setup.len,o.norm.lw]; omega)

/-- The only possible alternative to W forces the omitted first-row
entry above the original crossing value. -/
private theorem heavy (none : D.length = 0) (three : d = 3) (hw : h ∈ W)
    (hx : Feasible c R x) (fixed : Agree C x z)
    (yes : v < (↑((p :: W.erase h).map (other c x)).sum : Int)) : z p < x h := by
  have total := o.setup.total_eq x
  rw [hx.2, ← ((o.partition none three).map x).sum_nat, List.map_append, List.sum_append,
    List.map_congr_left fixed, Batch.list_mass x hw] at total
  have eq := o.total_eq
  rw [none, Nat.zero_mul] at eq
  have room := sum_other hx (p :: W.erase h)
  have capacity := swap_sum hw p c
  have exactK := o.norm.k_eq
  have gap := o.laws.gap_p o.norm h hw
  have reserve := o.laws.reserve_eq o.norm three
  have limit := mass_sum_le (U := L) (x := x) (y := c) (fun i _ => hx.1 i)
  rw [List.map_cons, List.sum_cons] at room
  omega

private theorem identify (hb : b ∈ W) (hx : Feasible c R x)
    (same : Agree (E.erase b) x z) (low : x p ≤ z p) (pass : PassN c 3 3 u v x) :
    D.length = 0 ∧ d = 3 ∧ v < (↑((p :: W.erase b).map (other c x)).sum : Int) := by
  obtain ⟨first, Y, nd, len, yes⟩ := pass
  have fixed := o.fixed hb same
  obtain ⟨i, iy, iw⟩ : ∃ i ∈ Y, i ∉ W := by
    apply Classical.byContradiction
    intro no
    have sub : Y ⊆ W := fun {_} hit => Decidable.byContradiction fun miss => no ⟨_,hit,miss⟩
    have perm := perm_subset nd o.norm.wd sub (len.trans o.norm.lw.symm)
    rw [(perm.map _).sum_nat] at yes
    exact o.low_failure hb hx same low yes first
  obtain ⟨positive, three⟩ := o.alternative fixed nd len yes iy iw
  have none : D.length = 0 := by
    by_cases pos : 0 < D.length
    · have := (o.exception pos).2.2.1
      have := o.norm.reserve_total o.setup
      omega
    omega
  have partition := o.partition none three
  obtain ⟨h, hw, hy⟩ := o.missing nd len iy iw
  have clean := List.nodup_cons.mpr
    ⟨fun hit => o.pw (List.mem_of_mem_erase hit), o.norm.wd.erase h⟩
  have size : (p :: W.erase h).length = 3 :=
    (List.perm_cons_erase hw).length_eq.symm.trans o.norm.lw
  have sub : Y ⊆ p :: W.erase h := by
    intro a ha
    rcases o.setup.full a with ae | rfl | al
    · have aw := (List.mem_append.mp (partition.mem_iff.mpr ae)).resolve_left
        (o.exclude fixed nd len yes a ha)
      exact List.mem_cons_of_mem _ (o.norm.wd.mem_erase_iff.mpr ⟨fun e => hy (e ▸ ha),aw⟩)
    · exact List.mem_cons_self
    · exact False.elim (o.no_tail fixed nd len yes a ha al)
  have perm := perm_subset nd clean sub (len.trans size.symm)
  rw [(perm.map _).sum_nat] at yes
  have big := o.heavy none three hw hx fixed yes
  have eq : h = b := by
    apply Decidable.byContradiction
    intro ne
    have := same h (o.setup.nd.mem_erase_iff.mpr ⟨ne,o.norm.we hw⟩)
    have := Batch.cell_le_mass z hw
    have := o.zw
    have := o.k_le
    have := o.jump.low
    omega
  exact ⟨none,three,eq ▸ yes⟩

theorem keep (hb : b ∈ W) (hx : Feasible c R x) (hy : Feasible c R y)
    (sx : Agree (E.erase b) x z) (sy : Agree (E.erase b) y z)
    (eq : x p = y p) (pass : PassN c 3 3 u v x) : PassN c 3 3 u v y := by
  have fixed := o.fixed hb sy
  by_cases high : z p < x p
  · exact o.high_success hy fixed (by omega)
  obtain ⟨none, three, yes⟩ := o.identify hb hx sx (by omega) pass
  have same : Agree (p :: W.erase b) x y := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hit
    · exact eq
    obtain ⟨ib,iw⟩ := o.norm.wd.mem_erase_iff.mp hit
    exact (sx.trans sy.symm) i (o.setup.nd.mem_erase_iff.mpr ⟨ib,o.norm.we iw⟩)
  rw [List.map_congr_left (same.other_row c)] at yes
  have big := o.heavy none three hb hy fixed yes
  exact ⟨o.complete_peak none fixed (o.wc hb) big, p :: W.erase b,
    List.nodup_cons.mpr ⟨fun hit => o.pw (List.mem_of_mem_erase hit),o.norm.wd.erase b⟩,
    (List.perm_cons_erase hb).length_eq.symm.trans o.norm.lw, yes⟩

end Transfers.Triple.Origin

namespace Transfers.Triple

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

theorem decides (s : Setup c R d u v E p L) (laws : Laws c R d u v E p L)
    (bd : Batch.Boundary p L i j) (hz : Feasible c R z) (hw : Feasible c R w)
    (tr : Transfer j i z w) (fail : ¬ AboveN z 3 u) (yes : PassN c 3 3 u v w)
    (chosen : ∀ {A W α t}, Normal c R u v E p L A W α t → b ∈ W) :
    DecidesOn c R (voteN c 3 3 u v) (E.erase b) z p := by
  obtain ⟨A,C,D,B,W,α,t,o⟩ := original s laws bd hz hw tr fail yes
  have hb := chosen o.norm
  intro x y hx hy sx sy eq
  rw [Bool.eq_iff_iff, voteN_true, voteN_true]
  exact ⟨o.keep hb hx hy sx sy eq, o.keep hb hy hx sy sx eq.symm⟩

#print axioms decides

end Transfers.Triple
