import JointSparse
import Ordered
import WitnessN

/-!
# A small endpoint when both rows fail

The capacity at i is below the second threshold t. If no large column
lies outside both witness sets, a single passing completion suffices
against every short list. Otherwise a change at three columns replaces
i by a large column and lets us use the sparse reply rule.
-/

namespace Transfers

variable {m : Nat} {c z x : Row m} {R h k d s t : Nat} {u v : Int}
  {E A H G U W : List (Fin m)} {i j g : Fin m}

private theorem threshold_three (st : Stage c z R h k d u v E i j A s)
    (tiny : c i < t) : 3 ≤ t := by
  have := st.jump.small j st.frame.ij.symm st.jump.mj
  have := st.jump.pos
  have := st.jump.low
  have := st.jump.room
  omega

/-- The passing transfer raises the second peak to v+1. All positions
outside that peak are now at most t-1. A hidden donor in W and a hidden
recipient in U can restore the cap without altering any queried cell. -/
private theorem no_spare (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H [] U W)
    (tiny : c i < t) (low : ∀ a ∈ U, other c z a ≤ 1) : False := by
  have rev := swap_stage st cy
  have three := threshold_three st tiny
  have pos := cy.pos
  have ij := st.frame.ij
  obtain ⟨r, hr, rj, ri, off⟩ := fill_pair (B := [j, i]) (r := other c z)
    (s := other c z j + 1) (t := other c z i - 1) rev.hz (by simp [ij.symm])
    (List.Perm.refl _) (fun _ _ => rfl) (by simp) cy.room
    (Nat.le_trans (Nat.sub_le ..) (rev.hz.1 i)) (by simp; omega)
  have unchanged (a) (ha : a ∈ E) : r a = other c z a :=
    off a (fun e => st.frame.mj (e ▸ ha)) (fun e => st.frame.mi (e ▸ ha))
  have fixed (a) (ha : a ∈ H) : r a = other c z a :=
    off a (fun e => cy.mi (e ▸ ha)) (fun e => cy.mj (e ▸ ha))
  have nd : (j :: H).Nodup := List.nodup_cons.mpr ⟨cy.mi, cy.nd⟩
  have len : (j :: H).length = k := cy.len
  have inc : (↑((j :: H).map r).sum : Int) = v + 1 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left fixed]
    have := cy.cap
    omega
  have yes : voteN c k h v u r = true := by
    apply voteN_true.mpr
    refine ⟨⟨j :: H, nd, len, by omega⟩,
      ⟨i :: A, List.nodup_cons.mpr ⟨st.jump.mi, st.jump.nd⟩, st.jump.len, ?_⟩⟩
    have same : A.map (other c r) = A.map z := by
      apply List.map_congr_left
      intro a ha
      have eq := off a (fun e => st.jump.mj (e ▸ ha)) (fun e => st.jump.mi (e ▸ ha))
      exact (congrArg (c a - ·) eq).trans (congrFun (other_other st.hz) a)
    rw [List.map_cons, List.sum_cons, same]
    have := st.jump.cap
    unfold other at ri pos ⊢
    omega
  have inside : ∀ a ∈ j :: H, t ≤ r a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hA
    · have := cy.low
      omega
    · rw [fixed a hA]
      exact cy.high a hA
  have outside : ∀ a, a ∉ j :: H → r a ≤ t - 1 := by
    intro a ha
    rw [List.mem_cons, not_or] at ha
    by_cases ae : a ∈ E
    · have aa : a ∈ A := Decidable.byContradiction fun miss =>
        List.not_mem_nil ((parts.g a).mpr ⟨ae, miss, ha.2⟩)
      have := low a ((parts.u a).mpr ⟨ae, aa, ha.2⟩)
      rw [unchanged a ae]
      omega
    · have ca : c a ≤ c i := by
        by_cases ai : a = i
        · exact Nat.le_of_eq (congrArg c ai)
        · exact (st.frame.tail a ae ai ha.1).1
      have := hr.1 a
      omega
  have sizes := parts.both st.frame st.jump.len cy.len
  simp only [List.length_nil, Nat.zero_add] at sizes
  apply static_obstruction rev.ok hr
  intro Q short
  obtain ⟨w, hw, wq⟩ := untouched (Q := Q) parts.nw (by omega)
  obtain ⟨a, ha, aq⟩ := untouched (Q := Q) parts.nu (by omega)
  obtain ⟨ae, _, ah⟩ := (parts.u a).mp ha
  have aj : a ≠ j := fun e => st.frame.mj (e ▸ ae)
  have win : w ∈ j :: H := List.mem_cons_of_mem _ ((parts.w w).mp hw).2.2
  have aout : a ∉ j :: H := by simp [aj, ah]
  have big := inside w win
  have little := low a ha
  rw [← unchanged a ae] at little
  have room := Nat.le_trans cy.low (Nat.le_trans (Nat.sub_le ..) (st.frame.dom a ae).2)
  obtain ⟨b, hb, no, _, agree⟩ := Joint.lower_first (s := t - 1) (B := [])
    hr nd len inc (fun p hp => Nat.le_trans (Nat.sub_le ..) (inside p hp)) outside
    win aout (by omega) (by omega) (by omega) (by simp) (by simp) wq aq
  exact ⟨b, hb, fun e => no (voteN_true.mp (e.symm.trans yes)).1,
    fun a h => (agree a h).symm⟩

/-- Keep the companion list and its values, with the original central
value at a new index. Checking the new outside bound completes the move. -/
private theorem recenter {a b : Fin m} (old : Cross c z h u i j A s)
    (ma : a ∉ A) (mb : b ∉ A) (val : x a = z i) (kept : ∀ p ∈ A, x p = z p)
    (pos : 0 < x b) (room : x a + 1 ≤ c a)
    (small : ∀ p, p ≠ a → p ∉ A → x p ≤ s) : Cross c x h u a b A s := by
  have mapEq := List.map_congr_left kept
  refine ⟨old.nd, old.len, ma, mb, pos, room, ?_, ?_, ?_, ?_, small⟩
  · rw [val, mapEq]
    exact old.cap
  · rw [List.map_cons, val, mapEq]
    exact old.att
  · rw [val]
    exact old.low
  · intro p hp
    rw [kept p hp]
    exact old.high p hp

/-- Put the old first-row recipient value at j and the old second-row
recipient value at g. The difference in capacity between g and j is
removed from the first-row value that moves from g to i. -/
private theorem move_three (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (tiny : c i < t)
    (ge : g ∈ E) (ga : g ∉ A) (gh : g ∉ H) :
    ∃ x, Feasible c R x ∧ Cross c x h u j g A s ∧
      Cross c (other c x) k v g j H t ∧ other c x g = other c z j ∧
      ∀ a ∈ A, x a = z a := by
  have gi : g ≠ i := fun e => st.frame.mi (e ▸ ge)
  have gj : g ≠ j := fun e => st.frame.mj (e ▸ ge)
  have cij := st.frame.ij
  have cg := (st.frame.dom g ge).2
  have gx := st.jump.small g gi ga
  have gy := cy.small g gj gh
  have tx := st.jump.low
  have ty := cy.low
  have room := st.jump.room
  have pos := st.jump.pos
  have cap := st.hz.1 j
  have capG := st.hz.1 g
  unfold other at gy ty
  have bound : z j + (c g - c j) ≤ z g := by omega
  let r : Row m := fun a => if a = g then z j + (c g - c j) else z a
  have nd : [i, j, g].Nodup := by simp [cij, gi.symm, gj.symm]
  have off : ∀ a, a ∉ [i, j, g] → r a = z a := by
    intro a ha
    have ag : a ≠ g := fun e => ha (by simp [e])
    simp [r, ag]
  have fit : ∀ a ∈ [g], r a ≤ c a := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    simp [r]
    omega
  obtain ⟨x, hx, xi, xj, away⟩ := fill_pair (r := r)
    (s := z g - (c g - c j)) (t := z i) st.hz nd (List.Perm.refl _)
    off fit (by omega) (by omega) (by simp [r]; omega)
  have xg : x g = z j + (c g - c j) := by
    rw [away g gi gj]
    simp [r]
  have same (a) (ai : a ≠ i) (aj : a ≠ j) (ag : a ≠ g) : x a = z a := by
    rw [away a ai aj]
    simp [r, ag]
  have fixedA (a) (ha : a ∈ A) : x a = z a :=
    same a (fun e => st.jump.mi (e ▸ ha)) (fun e => st.jump.mj (e ▸ ha))
      (fun e => ga (e ▸ ha))
  have fixedH (a) (ha : a ∈ H) : other c x a = other c z a :=
    congrArg (c a - ·) (same a (fun e => cy.mj (e ▸ ha)) (fun e => cy.mi (e ▸ ha))
      (fun e => gh (e ▸ ha)))
  have yg : other c x g = other c z j := by
    unfold other
    omega
  refine ⟨x, hx, ?_, ?_, yg, fixedA⟩
  · refine recenter st.jump st.jump.mj ga xj fixedA (by omega) (by omega) ?_
    intro a aj aa
    by_cases ai : a = i
    · subst a
      omega
    by_cases ag : a = g
    · subst a
      omega
    rw [same a ai aj ag]
    exact st.jump.small a ai aa
  · have positive : 0 < other c x j := by
      unfold other
      omega
    have space : other c x g + 1 ≤ c g :=
      Nat.le_trans (by rw [yg]; exact cy.room) cg
    refine recenter cy gh cy.mi yg fixedH positive space ?_
    intro a ag ah
    by_cases ai : a = i
    · subst a
      unfold other
      omega
    by_cases aj : a = j
    · subst a
      unfold other
      omega
    have eq : other c x a = other c z a := congrArg (c a - ·) (same a ai aj ag)
    rw [eq]
    exact cy.small a aj ah

/-- A small endpoint can be fixed in advance if G has a member to
replace it. The extra question now required is available because both
exclusive groups have at least d+1-|G| members. -/
theorem small_endpoint (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (tiny : c i < t) (low : ∀ a ∈ U, other c z a ≤ 1) : False := by
  by_cases empty : G = []
  · subst G
    exact no_spare st cy parts tiny low
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G empty
  obtain ⟨ge, ga, gh⟩ := (parts.g g).mp hg
  have gj : g ≠ j := fun e => st.frame.mj (e ▸ ge)
  obtain ⟨x, hx, first, second, value, fixed⟩ := move_three st cy tiny ge ga gh
  have first' : Cross c (other c (other c x)) h u j g A s := by
    rw [other_other hx]
    exact first
  have sizes := parts.both st.frame st.jump.len cy.len
  have len := List.length_erase_of_mem hg
  have size : d ≤ (G.erase g).length + W.length := by omega
  have fit : t ≤ c j := Nat.le_trans cy.low (Nat.sub_le ..)
  have room : other c x g + 1 ≤ c j := by
    rw [value]
    exact cy.room
  refine joint_sparse_aux (swap_stage st cy).ok (other_feasible hx) second first' gj
    (parts.ng.erase g) parts.nw ?_ ?_ fit size ?_
  · intro a ha
    obtain ⟨ag, aG⟩ := parts.ng.mem_erase_iff.mp ha
    obtain ⟨ae, aa, ah⟩ := (parts.g a).mp aG
    have high := (st.frame.dom a ae).2
    exact ⟨ag, fun e => st.frame.mj (e ▸ ae), ah, aa, Nat.le_trans room high, high⟩
  · intro a ha
    obtain ⟨ae, aa, ah⟩ := (parts.w a).mp ha
    have high := (st.frame.dom a ae).2
    exact ⟨ah, aa, Nat.le_trans room high, high⟩
  · intro Q short
    obtain ⟨a, ha, aq⟩ := untouched (Q := Q) parts.nu (by omega)
    obtain ⟨ae, aa, ah⟩ := (parts.u a).mp ha
    have le := low a ha
    have eq : other c x a = other c z a := congrArg (c a - ·) (fixed a aa)
    have := threshold_three st tiny
    exact ⟨a, aa, ah, aq, by omega, Nat.le_trans fit (st.frame.dom a ae).2⟩

#print axioms small_endpoint

end Transfers
