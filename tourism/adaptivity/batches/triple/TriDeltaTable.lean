import TriDeltaSlots

/-!
# Completing the ordered replies

The completed first row has the prescribed total and passes both tests.
The triple X consists of the raised entry, the reassigned movable
companions, and the original large companions.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}
variable {mode : Mode}

structure Table (c x : Row m) (R : Nat) (u v : Int) (E : List (Fin m)) (p : Fin m)
    (M C W : List (Fin m)) (α : Row m) (t : Nat) (X : List (Fin m)) (g : Fin m) : Prop where
  hx : Feasible c R x
  cut : One.Cut x 3 t (u + 1) X
  gx : g ∈ X
  gm : g ∈ M
  xg : x g = t + 1
  xp : x p ≤ t + 1
  cx : C ⊆ X
  same : Agree C x α
  high : C ≠ [] → ∀ i ∈ X, t + 1 ≤ x i
  cover : X ⊆ M ++ C
  inc : X ⊆ p :: E
  sum : (W.map x).sum = K c v W

theorem build (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (roles : Roles A α t B C)
    (plan : Plan c R d u v W L α t q S r w)
    (isPool : M = pool p B (ordinary E A W)) (tr : Trace Q M P D)
    (ok : mode.valid (d = 3) (Untouched Q L) D.length)
    (vals : (P ++ D).map x = B.map α ++ S ++ mode.last t q)
    (tail : Agree L x (mode.base r w)) (fixed : Agree C x α)
    (wval : (W.map x).Perm [K c v W,0,0]) :
    ∃ g X, Table c x R u v E p M C W α t X g ∧ Status c x Q M L X d t D.length g := by
  have b : Blocks M C W L := by rw [isPool]; exact blocks s n.toShape roles
  have order : (M ++ C ++ W ++ L).Perm (List.finRange m) := by
    rw [isPool]; exact blocks_perm s n.toShape roles
  have source (i) (hi : i ∈ M) : i ∈ p :: E := by
    rw [isPool] at hi
    exact List.mem_cons.mpr (n.in_pool roles (fun _ h => (mem_ordinary.mp h).1) hi)
  have capacity (i) (hi : i ∈ M) : t + 1 ≤ c i := by
    rcases List.mem_cons.mp (source i hi) with rfl | he
    · exact n.room
    exact Nat.le_trans n.room (s.high i he)
  obtain ⟨U, O, Z, loc, saved, init, last⟩ := split_order vals
  have perm : ((U ++ O) ++ Z).Perm M := loc ▸ tr.perm
  have nd := perm.symm.nodup b.md
  have front := (List.nodup_append.mp nd).1
  have ud := (List.nodup_append.mp front).1
  have um : U ⊆ M := fun {_} h => perm.subset (List.mem_append_left _ (List.mem_append_left _ h))
  have zm : Z ⊆ M := fun {_} h => perm.subset (List.mem_append_right _ h)
  obtain ⟨g, gz, xg, lo, ready⟩ := slots plan tr b.md loc ok last tail
  have uc := append_nd ud b.cd (fun i hi => b.mc i (um hi))
  have zu (a) (ha : a ∈ Z) : a ∉ U ++ C := by
    intro h
    exact (List.mem_append.mp h).elim
      (fun hit => apart nd (List.mem_append_left _ hit) ha) (b.mc a (zm ha))
  let X := g :: (U ++ C)
  have nx : X.Nodup := List.nodup_cons.mpr ⟨zu g gz, uc⟩
  have cc : C ⊆ X := fun {_} h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have cover : X ⊆ M ++ C := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hit
    · exact List.mem_append_left _ (zm gz)
    exact List.mem_append.mpr ((List.mem_append.mp hit).imp_left (fun e => um e))
  have inX : X ⊆ p :: E := by
    intro a ha
    exact (List.mem_append.mp (cover ha)).elim (source a)
      (fun h => List.mem_cons_of_mem _ (n.ae (roles.ca h)))
  have peak : ((U ++ C).map x).Perm (A.map α) := by
    rw [List.map_append, saved, List.map_congr_left fixed, ← List.map_append]
    exact roles.perm.map α
  have mapO (i) (hi : i ∈ O) : x i ≤ t := by
    apply plan.small
    rw [← init]
    exact List.mem_map_of_mem hi
  have mapU (i) (hi : i ∈ U) : x i ≤ t + 1 := by
    have val : x i ∈ B.map α := saved ▸ List.mem_map_of_mem hi
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp val
    exact eq ▸ roles.movable a ha
  have mfit (i) (hi : i ∈ M) : x i ≤ t + 1 := by
    rcases List.mem_append.mp (perm.mem_iff.mpr hi) with h | h
    · exact (List.mem_append.mp h).elim (mapU i) (fun e => Nat.le_succ_of_le (mapO i e))
    by_cases ig : i = g
    · exact Nat.le_of_eq (ig.symm ▸ xg)
    exact Nat.le_succ_of_le (lo i h ig)
  have ws : (W.map x).sum = K c v W := by simpa using wval.sum_nat
  have smallW (i) (hi : i ∈ W) := Nat.le_trans (Batch.cell_le_mass x hi)
    (show (W.map x).sum ≤ t by rw [ws]; exact up.k_le_t n)
  have lfit (i) (hi : i ∈ L) : x i ≤ min (c i) t := by
    rw [tail i hi]
    exact plan.fits _ i hi
  have all (i) : i ∈ M ∨ i ∈ C ∨ i ∈ W ∨ i ∈ L := by
    simpa only [List.mem_append, or_assoc] using order.mem_iff.mpr (List.mem_finRange i)
  have hx : Feasible c R x := by
    constructor
    · intro i
      rcases all i with hm | hc | hw | hl
      · exact Nat.le_trans (mfit i hm) (capacity i hm)
      · rw [fixed i hc]
        exact n.fit i (roles.ca hc)
      · exact Nat.le_trans (Nat.le_succ_of_le (smallW i hw)) (Nat.le_trans n.room (s.high i (n.we hw)))
      · exact (Nat.le_min.mp (lfit i hl)).1
    · rw [total, ← (order.map x).sum_nat]
      simp only [List.map_append, List.sum_append]
      rw [(tr.values vals).sum_nat, List.map_congr_left fixed, List.map_congr_left tail, ws]
      have eq := (roles.perm.map α).sum_nat
      rw [List.map_append, List.sum_append] at eq
      rw [List.sum_append, List.sum_append]
      have := plan.values ok
      have := n.j_eq s
      omega
  have cut : One.Cut x 3 t (u + 1) X := by
    refine ⟨nx, ?_, ?_, ?_, ?_⟩
    · have len := peak.length_eq
      rw [List.length_map, List.length_map, n.la] at len
      rw [List.length_cons, len]
    · rw [List.map_cons, List.sum_cons, xg, peak.sum_nat]
      have := n.cap
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hit
      · omega
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp (peak.mem_iff.mp (List.mem_map_of_mem hit))
      exact eq ▸ n.order _ hi
    · intro a away
      rcases all a with hm | hc | hw | hl
      · rcases List.mem_append.mp (perm.mem_iff.mpr hm) with h | h
        · rcases List.mem_append.mp h with hu | ho
          · exact False.elim (away (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))
          · exact mapO a ho
        exact lo a h (fun eq => away (List.mem_cons.mpr (.inl eq)))
      · exact False.elim (away (cc hc))
      · exact smallW a hw
      · exact (Nat.le_min.mp (lfit a hl)).2
  refine ⟨g, X, ⟨hx, cut, List.mem_cons_self, zm gz, xg,
    mfit p (by rw [isPool]; exact List.mem_cons_self), cc, fixed, ?_, cover, inX, ws⟩, ready X ?_⟩
  · intro nonempty a ha
    rcases List.mem_cons.mp ha with rfl | hit
    · exact Nat.le_of_eq xg.symm
    exact roles.keep_large nonempty peak hit
  · intro h hz hg hit
    exact (List.mem_cons.mp hit).elim hg (zu h hz)

#print axioms build

end Transfers.Triple.Delta
