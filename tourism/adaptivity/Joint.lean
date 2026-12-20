import Schedule
import PairTools

/-!
# When both rows fail

The two companion columns are fixed throughout. Among the remaining large
columns and the two ends of the original transfer, only the old recipient
can have too little capacity to play the donor. Thus any two unused places
can receive the terminal pair in a suitable order.
-/

namespace Transfers

variable {m : Nat} {c z r : Row m} {R d : Nat} {u v : Int}
  {E W U : List (Fin m)} {i j a h p q : Fin m}

/-- Complete two slots, already oriented so that q has room for the donor.
The contents of all previously queried variable slots are a permutation
of the original values on W. -/
private theorem joint_finish (jump : Jump c R u E z i j a) (both : Both c z v i j h)
    (free : ∀ k ∈ W, k ≠ i ∧ k ≠ a)
    (nd : (i :: j :: W).Nodup)
    (clearA : a ∉ i :: j :: W) (clearH : h ∉ i :: j :: W)
    (room : ∀ k ∈ i :: j :: W, c i ≤ c k)
    (perm : (p :: q :: U).Perm (i :: j :: W)) (high : c j ≤ c q)
    (values : (U.map r).Perm (W.map z)) (off : ∀ k, k ∉ i :: j :: W → r k = z k) :
    Fork c R (vote c u v) (i :: j :: W) false r p q := by
  have low : ∀ k ∈ U, r k ≤ min (z i) (z a) := by
    intro k hk
    obtain ⟨w, hw, ez⟩ := List.mem_map.mp
      (values.mem_iff.mp (List.mem_map_of_mem (f := r) hk))
    rw [← ez]
    exact jump.small _ (free w hw).1 (free w hw).2
  have space := jump.room
  have fit : ∀ k ∈ U, r k ≤ c k := by
    intro k hk
    have := room k (perm.mem_iff.mp (by simp [hk]))
    have := low k hk
    omega
  have sum : ((i :: j :: W).map z).sum = z i + z j + (U.map r).sum := by
    rw [values.sum_nat]
    simp [Nat.add_assoc]
  have cp := room p (perm.mem_iff.mp List.mem_cons_self)
  have cj := jump.hz.1 j
  have pos := jump.pos
  obtain ⟨x, hx, xp, xq, xo⟩ := fill_pair jump.hz nd perm off fit
    (s := z i) (t := z j) (by omega) (by omega) sum
  obtain ⟨y, hy, yp, yq, yo⟩ := fill_pair jump.hz nd perm off fit
    (s := z i + 1) (t := z j - 1) (by omega) (by omega) (by omega)
  have fixed : ∀ k, k ∉ i :: j :: W → k ≠ p ∧ k ≠ q ∧ x k = z k ∧ y k = z k := by
    intro k hk
    have miss := hk
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at miss
    exact ⟨miss.1, miss.2.1, (xo k miss.1 miss.2.1).trans (off k hk),
      (yo k miss.1 miss.2.1).trans (off k hk)⟩
  obtain ⟨ap, _, xa, ya⟩ := fixed a clearA
  obtain ⟨_, hq, _, yh⟩ := fixed h clearH
  have cap := jump.cap
  have no : ¬ Above x u := by
    apply below_pair ap (by simpa only [xp, xa] using Int.le_of_eq cap)
    intro k kp ka
    rw [xp, xa]
    by_cases kq : k = q
    · rw [kq, xq]
      exact jump.small j jump.ij.symm jump.aj.symm
    rw [xo k kp kq]
    by_cases ku : k ∈ U
    · exact low k ku
    have ko : k ∉ i :: j :: W := by
      rw [← perm.mem_iff]
      simp [kp, kq, ku]
    rw [off k ko]
    exact jump.small k (fun ki => ko (by simp [ki])) ka
  have yes : vote c u v y = true := by
    apply vote_true.mpr
    refine ⟨⟨p, a, ap.symm, ?_⟩, ⟨q, h, hq.symm, ?_⟩⟩
    · omega
    · have := both.pass
      unfold other at this ⊢
      omega
  exact ⟨x, y, hx, hy, fun e => no (vote_true.mp (e.trans yes)).1,
    fun k kp kq => ⟨xo k kp kq, yo k kp kq⟩, by simp⟩

private theorem erase_bound (L : List (Fin m)) (k : Fin m) :
    L.length ≤ (L.erase k).length + 1 := by
  by_cases hk : k ∈ L
  · rw [List.length_erase_of_mem hk]
    omega
  · rw [List.erase_of_not_mem hk]
    omega

/-- If both tests cross their caps on the same transfer, then no depth-d
tree suffices when d+2 large columns lie outside the transfer. -/
theorem joint_impossible (large : Large c E d) (ok : AdaptiveAtMost c R (vote c u v) d)
    (jump : Jump c R u E z i j a) (both : Both c z v i j h) : False := by
  let W := (E.erase a).erase h
  have mem : ∀ k, k ∈ W ↔ k ≠ h ∧ k ≠ a ∧ k ∈ E := by
    intro k
    rw [show W = (E.erase a).erase h from rfl,
        (large.nd.erase a).mem_erase_iff, large.nd.mem_erase_iff]
  have nd : (i :: j :: W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨jump.ij, fun e => jump.mi ((mem i).mp e).2.2⟩,
      fun e => jump.mj ((mem j).mp e).2.2, (large.nd.erase a).erase h⟩
  have clearA : a ∉ i :: j :: W := by simp [jump.ai, jump.aj, mem]
  have clearH : h ∉ i :: j :: W := by simp [both.hi, both.hj, mem]
  have free : ∀ k ∈ W, k ≠ i ∧ k ≠ a := by
    intro k hk
    obtain ⟨_, ka, ke⟩ := (mem k).mp hk
    exact ⟨fun ki => jump.mi (ki ▸ ke), ka⟩
  have high : ∀ k ∈ i :: j :: W, k ≠ i → c j ≤ c k := by
    intro k hk ki
    rcases List.mem_cons.mp hk with e | hk
    · exact False.elim (ki e)
    rcases List.mem_cons.mp hk with e | hk
    · exact Nat.le_of_eq (congrArg c e.symm)
    exact large.dom k ((mem k).mp hk).2.2 j jump.mj
  have room : ∀ k ∈ i :: j :: W, c i ≤ c k := by
    intro k hk
    by_cases ki : k = i
    · exact Nat.le_of_eq (congrArg c ki.symm)
    · exact Nat.le_trans both.order (high k hk ki)
  have bound : (i :: j :: W).length ≤ d + 1 := by
    apply schedule_pair (z := z) (L := W.map z) ok nd (by simp)
    intro p q U perm r values off
    by_cases qi : q = i
    · have pn := (List.nodup_cons.mp (perm.nodup_iff.mpr nd)).1
      have pi : p ≠ i := fun e => pn (by simp [e, qi])
      have cp := high p (perm.mem_iff.mp List.mem_cons_self) pi
      obtain ⟨x, y, hx, hy, flip, away, rest⟩ := joint_finish jump both free nd clearA clearH
        room ((List.Perm.swap p q U).trans perm) cp values off
      exact ⟨x, y, hx, hy, flip, fun k kp kq => away k kq kp, rest⟩
    · have cq := high q (perm.mem_iff.mp (by simp)) qi
      exact joint_finish jump both free nd clearA clearH room perm cq values off
  have := large.len
  have := erase_bound E a
  have := erase_bound (E.erase a) h
  simp only [List.length_cons, W] at bound
  omega

#print axioms joint_impossible

end Transfers
