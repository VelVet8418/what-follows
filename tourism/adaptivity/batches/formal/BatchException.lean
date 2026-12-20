import BatchDrop

/-!
# A companion in the witness pair or in the tail

Here the original first-row companion has the smaller entry t.
The original recipient therefore has room for A+1, not merely t+1.
The same order of replies handles both possible locations of that
companion and also the case t=1 with J=K.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {k l : Fin m} {r : Nat}

/-- Outside the pool, k is a companion of value t. The other witness
    entry h is zero. Inside the pool there remain r units besides A+1. -/
private structure Outside (c : Row m) (R : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m)) (b h : Fin m) (t : Nat)
    (k : Fin m) (z : Row m) (r : Nat) : Prop where
  miss : k ∉ pool E p b h
  kh : k ≠ h
  zk : z k = t
  zh : z h = 0
  zb : z b ≤ K c v b h
  fit : ∀ j, j ∉ pool E p b h → z j ≤ min (c j) t
  low : 2 ≤ t → ∀ j, j ∉ pool E p b h → j ≠ k → z j < t
  one : t = 1 → k ≠ b ∧ z b = K c v b h
  sum : r + z b + (L.map z).sum = t + J R u
  room : r ≤ 2 * (t - 1)

private theorem outside_tail (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t) (hl : l ∈ L) (fit : t ≤ c l)
    (eq : t = 1 → J R u = K c v b h) :
    ∃ z r, Outside c R u v E p L b h t l z r := by
  let B := if t = 1 then K c v b h else 0
  let r := if t = 1 then 0 else J R u
  let z : Row m := fun k => if k = l then t else if k = b then B else 0
  have lb : l ≠ b := fun e => s.disj n.hb (e ▸ hl)
  have lh : l ≠ h := fun e => s.disj n.hh (e ▸ hl)
  have zl : z l = t := by simp [z]
  have zh : z h = 0 := by simp [z, lh.symm, n.bh.symm]
  have zb : z b = B := by simp [z, lb.symm]
  have mass : (L.map z).sum = t := by
    have zero (k) (hk : k ∈ L.erase l) : z k = 0 := by
      obtain ⟨ne, mem⟩ := s.ld.mem_erase_iff.mp hk
      have kb : k ≠ b := fun e => s.disj n.hb (e ▸ mem)
      simp [z, ne, kb]
    rw [list_mass z hl, zl, List.map_congr_left (g := fun _ => 0) zero]
    simp [List.map_const', List.sum_replicate_nat]
  have kt := bounds.k_le_t n
  have jt := bounds.j_le_t n
  have pos := n.pos
  refine ⟨z, r, Normal.pool_tail s b h hl, lh, zl, zh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zb]
    unfold B
    split <;> omega
  · intro j _
    by_cases jl : j = l
    · rw [jl, zl]
      omega
    have := n.room
    have := s.high b n.hb
    by_cases jb : j = b
    · rw [jb, zb]
      unfold B
      split <;> omega
    · simp [z, jl, jb]
  · intro two j _ jl
    have ne : t ≠ 1 := by omega
    simp [z, jl, B, ne]; omega
  · intro one
    exact ⟨lb, by simp [zb, B, one]⟩
  · rw [zb, mass]
    by_cases one : t = 1
    · simp only [B, r, one, ite_true, eq one]
      omega
    · simp [B, r, one, Nat.add_comm]
  · unfold r
    split <;> omega

private theorem outside_pair (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) (jt : J R u ≤ t) (two : 2 ≤ t)
    (kt : K c v b h = t) :
    ∃ z r, Outside c R u v E p L b h t b z r := by
  let z : Row m := fun j => if j = b then t else 0
  have zb : z b = t := by simp [z]
  have zh : z h = 0 := by simp [z, n.bh.symm]
  have mass : (L.map z).sum = 0 := by
    have zero (k) (hk : k ∈ L) : z k = 0 := by
      have kb : k ≠ b := fun e => s.disj n.hb (e ▸ hk)
      simp [z, kb]
    rw [List.map_congr_left (g := fun _ => 0) zero]
    simp [List.map_const', List.sum_replicate_nat]
  refine ⟨z, J R u, (n.pool_off s).1, n.bh, zb, zh, by omega, ?_, ?_, ?_, by omega,
    by omega⟩
  · intro j _
    by_cases jb : j = b
    · rw [jb, zb]
      have := n.room
      have := s.high b n.hb
      omega
    · simp [z, jb]
  · intro _ j _ jb
    simp [z, jb, Nat.zero_lt_of_lt two]
  · intro one
    omega

private theorem outside_exists (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (place : K c v b h = t ∨ ∃ l ∈ L, t ≤ c l)
    (bad : t = 1 → J R u = K c v b h) :
    ∃ k z r, Outside c R u v E p L b h t k z r := by
  by_cases one : t = 1
  · have hl := List.getLast_mem s.tail
    exact ⟨_, outside_tail s bounds n hl (one.symm ▸ s.pos _) bad⟩
  rcases place with eq | ⟨l, hl, fit⟩
  · exact ⟨b, outside_pair s n (bounds.j_le_t n) (by have := n.pos; omega) eq⟩
  · exact ⟨l, outside_tail s bounds n hl fit bad⟩

/-- All the prepared entries are strictly below t. -/
private theorem prepare (size : 3 ≤ d) (pos : 1 ≤ t) (room : r ≤ 2 * (t - 1)) :
    ∃ values : List Nat, values.length + 1 = d ∧ values.sum = r ∧ ∀ n ∈ values, n < t := by
  let l := min r (t - 1)
  refine ⟨l :: (r - l) :: List.replicate (d - 3) 0, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · simp only [List.sum_cons, List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero]
    unfold l
    omega
  · intro k hk
    simp only [List.mem_cons, List.mem_replicate] at hk
    unfold l at hk
    omega

private theorem impossible (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t) (need : Necessary c R v b h)
    (room : A + 1 ≤ c p) (o : Outside c R u v E p L b h t k z r) : False := by
  let M := pool E p b h
  have nd := Normal.pool_nd s b h
  obtain ⟨mb, mh⟩ := n.pool_off s
  obtain ⟨values, size, sum, low⟩ := prepare s.three n.pos o.room
  have order := n.order
  have pos := n.pos
  apply last_obstruction (T := A + 1) s.ok nd (n.pool_len s) mb mh n.bh z size
    (fun j hj => by have := low j hj; omega)
  intro x i hi xi perm off
  have ix (j) (hj : j ∉ M) : i ≠ j := fun e => hj (e ▸ hi)
  have ib := ix b mb
  have ih := ix h mh
  have ik := ix k o.miss
  have xk := (off k o.miss).trans o.zk
  have xh := (off h mh).trans o.zh
  have xb := off b mb
  have pair : x b + x h ≤ K c v b h := by have := o.zb; omega
  have smallM (j) (hj : j ∈ M) (ji : j ≠ i) : x j < t :=
    low _ (perm.mem_iff.mp (List.mem_map_of_mem ((List.mem_erase_of_ne ji).mpr hj)))
  have small (j) (ji : j ≠ i) : x j ≤ t := by
    by_cases hj : j ∈ M
    · exact Nat.le_of_lt (smallM j hj ji)
    · rw [off j hj]
      exact Nat.le_trans (o.fit j hj) (Nat.min_le_right ..)
  have hx : Feasible c R x := by
    constructor
    · intro j
      by_cases hj : j ∈ M
      · have := n.pool_cap s j hj
        by_cases ji : j = i
        · subst j
          omega
        · have := smallM j hj ji
          omega
      · rw [off j hj]
        exact Nat.le_trans (o.fit j hj) (Nat.min_le_left ..)
    · have xl (j) (hj : j ∈ L) : x j = z j := off j (Normal.pool_tail s b h hj)
      rw [n.pool_total s, list_mass x hi, perm.sum_nat, sum, List.map_congr_left xl]
      have := n.j_eq s
      have := o.sum
      omega
  have pass : Pass c u v x :=
    ⟨⟨i, k, ik, by have := n.cap; omega⟩,
      ⟨b, h, n.bh, (pair_pass_iff hx n.k_eq).mpr pair⟩⟩
  refine ⟨hx, pass, ?_, ?_, ?_⟩
  · intro j hj ji
    have := n.pool_cap s j hj
    exact flip_primary hx ji.symm xi n.cap order (by omega) (smallM j hj ji) small
  · intro j hj
    have he : j ∈ E := by rcases hj with rfl | rfl; exact n.hb; exact n.hh
    have := s.high j he
    exact flip_witness need hx ib ih n.bh xi n.cap order small (bounds.k_le_t n) pair hj
      (by omega)
  · have low' (two : 2 ≤ t) (j) (ji : j ≠ i) (jk : j ≠ k) : x j < t := by
      by_cases hj : j ∈ M
      · exact smallM j hj ji
      · rw [off j hj]
        exact o.low two j hj jk
    have one (ht : t = 1) : k ≠ b ∧ x b = K c v b h :=
      ⟨(o.one ht).1, xb.trans (o.one ht).2⟩
    obtain ⟨y, hy, tr, fail⟩ :=
      flip_companion need hx ik ih o.kh n.bh xi xk xh n.cap order pos (s.pos h) low' one
    exact ⟨y, hy, fail, transfer_agree tr o.miss mh⟩

theorem exceptional_parameters (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t) (need : Necessary c R v b h)
    (room : A + 1 ≤ c p) (place : K c v b h = t ∨ ∃ l ∈ L, t ≤ c l) :
    t = 1 ∧ J R u = 0 ∧ K c v b h = 1 := by
  have bad : ¬ (t = 1 → J R u = K c v b h) := by
    intro same
    obtain ⟨k, z, r, o⟩ := outside_exists s bounds n place same
    exact impossible s bounds n need room o
  have ht : t = 1 := Decidable.byContradiction (fun e => bad fun h => False.elim (e h))
  have ne : J R u ≠ K c v b h := fun eq => bad fun _ => eq
  have := bounds.k_le_t n
  have := bounds.j_le_k n
  omega

#print axioms exceptional_parameters

end Transfers.Batch
