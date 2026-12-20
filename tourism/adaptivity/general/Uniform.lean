import UniformTools
import Strategies
import Ordered

/-!
# The remaining sparse case at second-row threshold one

A block of equal-capacity columns allows its first-row multiset to be
answered in any order. In the presence of an outside tie, reserve two tied
entries. With no outside tie, reserve the full entry of the passing row.
-/

namespace Transfers

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
variable {i j a : Fin m} {E A H G U W V D : List (Fin m)}

namespace Uniform

/-- Shift a unit from a to i. Another occurrence of s can replace a in
    the first peak. The new second-row value at a beats its old threshold. -/
private theorem raise_from_tie (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H 1)
    (zi : z i = s) (ha : a ∈ A) (ma : a ∉ H) (za : z a = s) (ca : c a = s + 1)
    (outside : ∃ b, b ≠ i ∧ b ∉ A ∧ z b = s) :
    ∃ y, Feasible c R y ∧ voteN c h k u v z ≠ voteN c h k u v y ∧
      y i = s + 1 ∧ y a = s - 1 ∧ (∀ b, b ≠ i → b ≠ a → y b = z b) := by
  have jump := st.jump
  have ia : i ≠ a := fun e => jump.mi (e.symm ▸ ha)
  have ja : j ≠ a := fun e => jump.mj (e.symm ▸ ha)
  have pos := jump.pos
  have small := jump.small j st.frame.ij.symm jump.mj
  have room := jump.room
  have nd : [i, a].Nodup := by simp [ia]
  obtain ⟨y, hy, yi, ya, same⟩ := fill_pair (r := z) (s := s + 1) (t := s - 1)
    st.hz nd (List.Perm.refl _) (fun _ _ => rfl) (by simp)
      (by omega) (by omega) (by simp; omega)
  have second : AboveN (other c y) k v := by
    apply One.overtake (b := a) (cut_of_cross cy) cy.att
    · intro r hr
      have ri : r ≠ i := by
        intro e
        subst r
        simp [cy.mj, st.frame.ij] at hr
      have ra : r ≠ a := by
        intro e
        subst r
        simp [ma, ja.symm] at hr
      simp [other, same r ri ra]
    · simp [ma, ja.symm]
    · unfold other
      omega
  obtain ⟨b, bi, mb, zb⟩ := outside
  have ba : b ≠ a := fun e => mb (e.symm ▸ ha)
  have yb := (same b bi ba).trans zb
  have rest : (A.erase a).map y = (A.erase a).map z := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨ra, inA⟩ := jump.nd.mem_erase_iff.mp hr
    exact same r (fun e => jump.mi (e ▸ inA)) ra
  have first : AboveN y h u := by
    have miss (r) (hr : r ∉ A) : r ∉ A.erase a :=
      fun he => hr (List.mem_of_mem_erase he)
    have inside : (i :: b :: A.erase a).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨bi.symm, miss _ jump.mi⟩, miss _ mb, jump.nd.erase a⟩
    refine ⟨_, inside, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, List.length_erase_of_mem ha]
      have := List.length_pos_of_mem ha
      have := jump.len
      omega
    · have old := jump.cap
      rw [((List.perm_cons_erase ha).map z).sum_nat, List.map_cons, List.sum_cons] at old
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, rest]
      omega
  have win : voteN c h k u v y = true := voteN_true.mpr ⟨first, second⟩
  exact ⟨y, hy, fun e => (cut_of_cross jump).fails (voteN_true.mp (e.trans win)).1,
    yi, ya, same⟩

/-- Every selection of the last two places supports the same pair of
    opposite answers as the original positions i and a. -/
theorem tie_case (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H 1)
    (zi : z i = s) (ha : a ∈ A) (ma : a ∉ H) (za : z a = s)
    (nd : (i :: a :: D).Nodup) (count : d + 2 ≤ (i :: a :: D).length)
    (flat : ∀ p ∈ i :: a :: D, c p = s + 1)
    (outside : ∃ b, b ≠ i ∧ b ∉ A ∧ z b = s) : False := by
  obtain ⟨y, hy, diff, yi, ya, same⟩ :=
    raise_from_tie st cy zi ha ma za (flat a (by simp)) outside
  have rest : D.map y = D.map z := by
    apply List.map_congr_left
    intro p hp
    have away := nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at away
    exact same p (fun e => away.1.2 (e ▸ hp)) (fun e => away.2.1 (e ▸ hp))
  have bound : (i :: a :: D).length + 0 ≤ d + 1 := by
    apply schedule_pairN (z := z) (L := D.map z) st.ok nd (by simp)
    intro p q T loc r vals off
    have failing : ((i :: a :: D).map z).Perm (s :: s :: T.map r) := by
      rw [List.map_cons, List.map_cons, zi, za]
      exact (vals.symm.cons s).cons s
    have passing : ((i :: a :: D).map y).Perm ((s + 1) :: (s - 1) :: T.map r) := by
      rw [List.map_cons, List.map_cons, yi, ya, rest]
      exact (vals.symm.cons _).cons _
    have off' (w) (hw : w ∉ i :: a :: D) : r w = y w := by
      apply (off w hw).trans
      simp at hw
      exact (same w hw.1 hw.2.1).symm
    obtain ⟨x', hx', lose, first⟩ := fill_order st.hz nd flat loc failing off h k u v
    obtain ⟨y', hy', win, second⟩ := fill_order hy nd flat loc passing off' h k u v
    exact ⟨x', y', hx', hy', by rw [lose, win]; exact diff,
      fun w wp wq => ⟨first w wp wq, second w wp wq⟩, by intro Q hq; omega⟩
  omega

/-- With no outside tie, every position of i :: U is in the selected peak.
    Place the multiset for the passing row there and debit j by one unit. -/
private theorem ordered_passing (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H 1) (parts : Parts E A H [] U W)
    (zi : z i = s) (flat : ∀ p ∈ i :: U, c p = s + 1)
    (nd : (i :: U).Nodup) (r : Row m)
    (vals : ((i :: U).map r).Perm ((s + 1) :: U.map z))
    (off : ∀ b, b ∉ i :: U → r b = answerAt z j (z j - 1) b) :
    Feasible c R r ∧ One.Cut r h s (u + 1) (i :: A) ∧ voteN c h k u v r = true := by
  have jump := st.jump
  have old := cut_of_cross jump
  have sub : i :: U ⊆ i :: A := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((parts.u b).mp h).2.1
  have noH (b) (hb : b ∈ H) : b ∉ i :: U := by
    intro e
    rcases List.mem_cons.mp e with rfl | e
    · exact cy.mj hb
    · exact ((parts.u b).mp e).2.2 hb
  have notX : j ∉ i :: A := by simp [st.frame.ij.symm, jump.mj]
  have notU : j ∉ i :: U := fun hj => notX (sub hj)
  have rj : r j = z j - 1 := by simpa [answerAt] using off j notU
  have fixed (b) (hb : b ∉ j :: i :: U) : r b = z b := by
    rw [List.mem_cons, not_or] at hb
    simpa [answerAt, hb.1] using off b hb.2
  have keep (b) (bj : b ≠ j) (out : b ∉ i :: U) : r b = z b :=
    fixed b (fun h => (List.mem_cons.mp h).elim bj out)
  have limits (b) (hb : b ∈ i :: U) : s ≤ r b ∧ r b ≤ c b := by
    rw [flat b hb]
    have mem := vals.mem_iff.mp (List.mem_map_of_mem (f := r) hb)
    rcases List.mem_cons.mp mem with eq | hm
    · omega
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      have bound := st.hz.1 a
      have high := jump.high a ((parts.u a).mp ha).2.1
      rw [flat a (List.mem_cons_of_mem i ha)] at bound
      omega
  have pos := jump.pos
  have nd' := List.nodup_cons.mpr ⟨notU, nd⟩
  have eq : ((j :: i :: U).map r).sum = ((j :: i :: U).map z).sum := by
    rw [List.map_cons, List.sum_cons, vals.sum_nat]
    simp only [List.map_cons, List.sum_cons]
    omega
  have valid : Feasible c R r := by
    refine ⟨?_, (total_eq_of_partial_sum nd' fixed eq).trans st.hz.2⟩
    intro b
    have bound := st.hz.1 b
    by_cases hb : b ∈ i :: U
    · exact (limits b hb).2
    by_cases bj : b = j
    · subst b
      omega
    · rw [keep b bj hb]
      exact bound
  have cut : One.Cut r h s (u + 1) (i :: A) := by
    refine ⟨old.nd, old.len, ?_, ?_, ?_⟩
    · have sub' : j :: i :: U ⊆ j :: i :: A := by
        intro b hb
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right (fun e => sub e))
      have sum := sum_on_superset nd' (List.nodup_cons.mpr ⟨notX, old.nd⟩) sub' fixed eq
      simp only [List.map_cons, List.sum_cons] at sum ⊢
      have := jump.cap
      omega
    · intro b hb
      by_cases mem : b ∈ i :: U
      · exact (limits b mem).1
      have bj : b ≠ j := fun e => notX (e ▸ hb)
      rw [keep b bj mem]
      exact old.high b hb
    · intro b hb
      have low := old.low b hb
      have miss : b ∉ i :: U := fun e => hb (sub e)
      by_cases bj : b = j
      · subst b
        omega
      · rw [keep b bj miss]
        exact low
  refine ⟨valid, cut, voteN_true.mpr ⟨cut.passes, j :: H,
    List.nodup_cons.mpr ⟨cy.mi, cy.nd⟩, cy.len, ?_⟩⟩
  have sameH : H.map (other c r) = H.map (other c z) := by
    apply List.map_congr_left
    intro b hb
    have bj : b ≠ j := fun e => cy.mi (e ▸ hb)
    simp [other, keep b bj (noH b hb)]
  rw [List.map_cons, List.sum_cons, sameH]
  have := st.hz.1 j
  have cap := cy.cap
  unfold other at cap ⊢
  omega

/-- Without an outside tie, a still hidden full donor and a hidden member
    of W permit a transfer reversing the decision. -/
theorem strict_case (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H 1) (parts : Parts E A H [] U W)
    (zi : z i = s) (flat : ∀ p ∈ i :: U, c p = s + 1)
    (strict : ∀ b, b ≠ i → b ∉ A → z b < s) : False := by
  obtain ⟨sizeU, sizeW⟩ := parts.both st.frame st.jump.len cy.len
  simp only [List.length_nil, Nat.zero_add] at sizeU sizeW
  have mU : i ∉ U := fun e => st.frame.mi ((parts.u i).mp e).1
  have nd := List.nodup_cons.mpr ⟨mU, parts.nu⟩
  have bound : d + 1 ≤ d := by
    apply schedule_values (z := answerAt z j (z j - 1))
      (L := U.map z ++ [s + 1]) st.ok nd (by simp)
    intro F C Q loc outside short r vals off
    have values : ((i :: U).map r).Perm ((s + 1) :: U.map z) := by
      apply (loc.map r).symm.trans
      rw [vals]
      exact List.perm_append_comm
    obtain ⟨hr, cut, passed⟩ := ordered_passing st cy parts zi flat nd r values off
    have ne : C ≠ [] := by
      have len := loc.length_eq
      intro e
      simp [e] at len
      omega
    obtain ⟨p, hp, rp⟩ := last_free ne vals
    have pV : p ∈ i :: U := loc.subset (List.mem_append.mpr (.inr hp))
    have pX : p ∈ i :: A := by
      rcases List.mem_cons.mp pV with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((parts.u p).mp h).2.1
    have missP : p ∉ F ++ Q := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact (List.nodup_append.mp (loc.symm.nodup nd)).2.2 p h p hp rfl
      · exact outside p h pV
    obtain ⟨w, hw, missW⟩ := untouched (Q := F ++ Q) parts.nw (by
      rw [List.length_append]
      omega)
    obtain ⟨we, wa, _⟩ := (parts.w w).mp hw
    have wi : w ≠ i := fun e => st.frame.mi (e ▸ we)
    have wj : w ≠ j := fun e => st.frame.mj (e ▸ we)
    have wX : w ∉ i :: A := by simp [wi, wa]
    have wV : w ∉ i :: U := by simp [wi, parts.u, wa]
    have rw' : r w < s := by
      rw [off w wV]
      simpa [answerAt, wj] using strict w wi wa
    have room : s ≤ c w := by
      have := (st.frame.dom _ we).1
      have := st.jump.room
      omega
    obtain ⟨y, hy, no, agree⟩ := One.restore hr cut pX (by omega) wX rw' room missP missW
    exact ⟨r, y, hr, hy, fun e => no (voteN_true.mp (e.symm.trans passed)).1,
      fun _ _ => rfl, fun t ht => (agree t ht).symm⟩
  omega

end Uniform

/-- When all exclusive columns in the first witness have tight capacities,
    the first transfer endpoint and every neutral prefix column share the
    same capacity. One tied donor suffices in the exclusive set. -/
theorem uniform_sparse (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (one : t = 1) (mass : 2 ≤ (U.map (other c z)).sum)
    (poor : (U.map (other c z)).sum < d - G.length)
    (tight : ∀ a ∈ U, c a < s + 2) : False := by
  subst t
  obtain ⟨count, _⟩ := parts.both st.frame st.jump.len cy.len
  have nonempty : 0 < U.length := by omega
  have choice : ∃ a ∈ U, 0 < other c z a := by
    apply Classical.byContradiction
    intro none
    have zero : ∀ a ∈ U, other c z a = 0 :=
      fun a ha => Nat.eq_zero_of_not_pos fun e => none ⟨a, ha, e⟩
    rw [List.map_congr_left zero] at mass
    simp [List.map_const', List.sum_replicate_nat] at mass
  obtain ⟨a, ha, positive⟩ := choice
  obtain ⟨ae, aa, ah⟩ := (parts.u a).mp ha
  have low := st.jump.low
  have room := st.jump.room
  have ci : c i = s + 1 := by
    have := (st.frame.dom a ae).1
    have := tight a ha
    omega
  have zi : z i = s := by omega
  have upperU (p) (hp : p ∈ U) : c p = s + 1 := by
    have := (st.frame.dom p ((parts.u p).mp hp).1).1
    have := tight p hp
    omega
  have za : z a = s := by
    have := st.jump.high a aa
    have := upperU a ha
    unfold other at positive
    omega
  have neutral (g) (hg : g ∈ G) : c g = s + 1 ∧ z g = s := by
    obtain ⟨ge, ga, gh⟩ := (parts.g g).mp hg
    have gx := st.jump.small g (fun eq => st.frame.mi (eq ▸ ge)) ga
    have gy := cy.small g (fun eq => st.frame.mj (eq ▸ ge)) gh
    have := (st.frame.dom g ge).1
    unfold other at gy
    omega
  by_cases tie : ∃ b, b ≠ i ∧ b ∉ A ∧ z b = s
  · let D := U.erase a ++ G
    have disj (p) (hp : p ∈ U) (q) (hq : q ∈ G) : p ≠ q := by
      intro eq
      exact ((parts.g q).mp hq).2.1 (eq ▸ ((parts.u p).mp hp).2.1)
    have ndD : D.Nodup := List.nodup_append.mpr ⟨parts.nu.erase a, parts.ng,
      fun p hp => disj p (List.mem_of_mem_erase hp)⟩
    have aD : a ∉ D := by
      intro e
      exact (List.mem_append.mp e).elim parts.nu.not_mem_erase (fun g => disj a ha a g rfl)
    have info (p) (hp : p ∈ a :: D) : p ∈ E ∧ c p = s + 1 := by
      rcases List.mem_cons.mp hp with rfl | hd
      · exact ⟨ae, upperU _ ha⟩
      rcases List.mem_append.mp hd with he | hg
      · have hu := List.mem_of_mem_erase he
        exact ⟨((parts.u _).mp hu).1, upperU _ hu⟩
      · exact ⟨((parts.g _).mp hg).1, (neutral _ hg).1⟩
    have nd : (i :: a :: D).Nodup := List.nodup_cons.mpr
      ⟨fun h => st.frame.mi (info i h).1, List.nodup_cons.mpr ⟨aD, ndD⟩⟩
    apply Uniform.tie_case st cy zi aa ah za nd _ _ tie
    · simp only [D, List.length_cons, List.length_append, List.length_erase_of_mem ha]
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ci
      · exact (info p h).2
  · have strict (b) (bi : b ≠ i) (ba : b ∉ A) : z b < s := by
      have := st.jump.small b bi ba
      have ne : z b ≠ s := fun e => tie ⟨b, bi, ba, e⟩
      omega
    have empty : G = [] := by
      cases G with
      | nil => rfl
      | cons b G =>
        have hb : b ∈ b :: G := List.mem_cons_self
        obtain ⟨be, ba, _⟩ := (parts.g b).mp hb
        exact False.elim (tie ⟨b, fun e => st.frame.mi (e ▸ be), ba, (neutral b hb).2⟩)
    subst G
    apply Uniform.strict_case st cy parts zi _ strict
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ci
    · exact upperU p h

#print axioms uniform_sparse

end Transfers
