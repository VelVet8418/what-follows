import TriStamp
import TriDeltaTrace

/-!
# Counting observations in disjoint blocks

A replay with a distinguished first answer and two subsequent zeros
always leaves an unasked zero unless the triple has been exhausted.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}

theorem hidden_zero (game : Replay W [k, 0, 0] z Q x) (miss : ¬ W ⊆ Q) :
    ∃ i ∈ W, i ∉ Q ∧ x i = 0 := by
  obtain ⟨P, D, trace, vals, _⟩ := game
  have pos : 0 < D.length := by
    apply List.length_pos_iff.mpr
    intro nil
    apply miss
    intro a ha
    have := trace.perm.mem_iff.mpr ha
    rw [nil, List.append_nil] at this
    exact trace.asked this
  have len := (trace.values vals).length_eq
  simp only [List.length_map, List.length_cons, List.length_nil] at len
  have count := trace.length
  have zero : 0 ∈ D.map x := by
    rw [(Trace.pieces vals).2]
    rcases (show P.length = 0 ∨ P.length = 1 ∨ P.length = 2 by omega) with e | e | e <;>
      simp [e]
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp zero
  exact ⟨i, trace.hidden hi, trace.free i hi, eq⟩

theorem bill (tr : Trace Q M P D) (nd : M.Nodup) (nu : U.Nodup)
    (sep : ∀ i ∈ M, i ∉ U) (paid : U ⊆ Q) : P.length + U.length ≤ Q.length := by
  have np := (List.nodup_append.mp (tr.perm.symm.nodup nd)).1
  have clean := append_nd np nu (fun _ hp => sep _ (tr.inside hp))
  have sub : P ++ U ⊆ Q := fun {_} h => (List.mem_append.mp h).elim
    (fun hit => tr.asked hit) (fun hit => paid hit)
  simpa only [List.length_append] using clean.length_le_of_subset sub

structure Blocks (M C W L : List (Fin m)) : Prop where
  md : M.Nodup
  cd : C.Nodup
  wd : W.Nodup
  ld : L.Nodup
  mc : ∀ i ∈ M, i ∉ C
  mw : ∀ i ∈ M, i ∉ W
  ml : ∀ i ∈ M, i ∉ L
  cw : ∀ i ∈ C, i ∉ W
  cl : ∀ i ∈ C, i ∉ L
  wl : ∀ i ∈ W, i ∉ L

theorem blocks (s : Setup c R d u v E p L) (n : Shape c u E p A W α t)
    (roles : Roles A α t B C) : Blocks (pool p B (ordinary E A W)) C W L := by
  have ge : ordinary E A W ⊆ E := fun {_} h => (mem_ordinary.mp h).1
  have ga (i) (hi : i ∈ ordinary E A W) := (mem_ordinary.mp hi).2.1
  refine ⟨n.clean s roles (rest_nd s.nd _) ge ga, roles.cn n.ad, n.wd, s.ld, ?_, ?_, ?_,
    fun i hi => n.aw i (roles.ca hi), fun _ hi => s.disj (n.ae (roles.ca hi)),
    fun _ hi => s.disj (n.we hi)⟩
  · intro i hi hc
    rcases List.mem_cons.mp hi with rfl | h
    · exact n.pa s (roles.ca hc)
    exact (List.mem_append.mp h).elim (fun hb => roles.bc hb hc)
      (fun hg => ga _ hg (roles.ca hc))
  · intro i hi hw
    rcases List.mem_cons.mp hi with rfl | h
    · exact n.pw s hw
    exact (List.mem_append.mp h).elim (fun hb => n.aw _ (roles.ba hb) hw)
      (fun hg => (mem_ordinary.mp hg).2.2 hw)
  · intro i hi hl
    exact (n.in_pool roles ge hi).elim (s.lp hl) (s.outside hl)

theorem blocks_perm (s : Setup c R d u v E p L) (n : Shape c u E p A W α t)
    (roles : Roles A α t B C) :
    (pool p B (ordinary E A W) ++ C ++ W ++ L).Perm (List.finRange m) := by
  have b := blocks s n roles
  have nc := append_nd b.md b.cd b.mc
  have nw := append_nd nc b.wd (fun i hi =>
    (List.mem_append.mp hi).elim (b.mw i) (b.cw i))
  have nl := append_nd nw b.ld (fun i hi =>
    (List.mem_append.mp hi).elim (fun h => (List.mem_append.mp h).elim (b.ml i) (b.cl i)) (b.wl i))
  apply (List.perm_ext_iff_of_nodup nl (List.nodup_finRange _)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  rcases s.full i with he | rfl | hl
  · by_cases hw : i ∈ W
    · simp [hw]
    by_cases ha : i ∈ A
    · rcases roles.split ha with hb | hc
      · simp [pool, hb]
      · simp [hc]
    simp [pool, he, ha, hw]
  · simp [pool]
  · simp [hl]

namespace Blocks

variable (b : Blocks M C W L) (tr : Trace Q M P D)
include b tr

theorem missed (short : Q.length < P.length + W.length) : ¬ W ⊆ Q :=
  fun paid => Nat.not_le_of_lt short (bill tr b.md b.wd b.mw paid)

theorem missed_with_fixed (paid : C ⊆ Q) (short : Q.length < P.length + C.length + W.length) :
    ¬ W ⊆ Q := by
  intro all
  have cnt := bill tr b.md (append_nd b.cd b.wd b.cw)
    (fun i hi h => (List.mem_append.mp h).elim (b.mc i hi) (b.mw i hi))
    (fun {_} h => (List.mem_append.mp h).elim (fun e => paid e) (fun e => all e))
  rw [List.length_append] at cnt
  omega

theorem missed_with_tail (used : ¬ Untouched Q L)
    (short : Q.length < P.length + W.length + 1) : ¬ W ⊆ Q := by
  intro all
  apply used
  intro a ha aq
  have nd := List.nodup_cons.mpr ⟨fun e => b.wl a e ha, b.wd⟩
  have cnt := bill tr b.md nd
    (fun i hi h => (List.mem_cons.mp h).elim
      (fun eq => b.ml i hi (eq.symm ▸ ha)) (b.mw i hi))
    (fun {_} h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ aq) (fun e => all e))
  rw [List.length_cons] at cnt
  omega

theorem clear_tail (paid : C ⊆ Q) (short : Q.length ≤ P.length + C.length) :
    Untouched Q L := by
  intro a ha aq
  have nd := List.nodup_cons.mpr ⟨fun e => b.cl a e ha, b.cd⟩
  have cnt := bill tr b.md nd
    (fun i hi h => (List.mem_cons.mp h).elim
      (fun eq => b.ml i hi (eq.symm ▸ ha)) (b.mc i hi))
    (fun {_} h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ aq) (fun e => paid e))
  rw [List.length_cons] at cnt
  omega

end Blocks

#print axioms blocks_perm
#print axioms hidden_zero

end Transfers.Triple.Delta
