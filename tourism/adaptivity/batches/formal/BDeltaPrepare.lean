import BatchBuild
import BDeltaPlay

/-!
# Preparing the pool and tail in the case J > K

Use as much of the excess J-K as possible in the tail. Its allocation
has a positive entry, the pivot. Put the rest in the free positions
of the prefix, leaving room for an extra unit in the final small place.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {c : Row m} {R d A t : Nat} {u v : Int}
  {p a b h : Fin m} {E L : List (Fin m)} {g : Schedule m} {D : List Nat}

/-- D consists of the ordinary small replies preceding the last two
positions. A movable companion is always assigned before those replies. -/
structure Plan (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m)) (p : Fin m)
    (L : List (Fin m)) (a b h : Fin m) (A t : Nat) (g : Schedule m) (D : List Nat) : Prop where
  b_eq : g.b = b
  h_eq : g.h = h
  mass : g.mass = K c v b h
  high : g.high = t + 1
  low : g.low < t
  ordinary : ∀ z ∈ D, z ≤ t
  tail : g.pivot ∈ L
  pos : 0 < g.base g.pivot
  fit : ∀ k ∈ L, g.base k ≤ min (c k) t
  keep : g.base a = A
  total : D.sum + g.low + K c v b h + (L.map g.base).sum = J R u
  form : (A ≤ t + 1 ∧ g.pool = a :: p :: rest E a b h ∧ g.front = A :: D) ∨
    (t + 1 < A ∧ g.pool = p :: rest E a b h ∧ g.front = D)

private theorem ordinary_replies {G : List (Fin m)} {r : Nat} (nd : G.Nodup)
    (pos : 1 ≤ G.length) (lt : r < G.length * t) :
    ∃ (D : List Nat) (q : Nat), D.length + 1 = G.length ∧ q < t ∧
      (∀ z ∈ D, z ≤ t) ∧ D.sum + q = r := by
  have len : G.tail.length + 1 = G.length := by rw [List.length_tail]; omega
  have eq : G.tail.length * t + t = G.length * t := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, len]
  let q := r - G.tail.length * t
  have small : q < t := by
    have posT : 0 < t := by
      by_cases zero : t = 0
      · simp [zero] at lt
      omega
    unfold q
    omega
  obtain ⟨x, sum, fit, _⟩ := allocate_flat (t := t) (r := r - q) nd.tail (by unfold q; omega)
  refine ⟨G.tail.map x, q, by rw [List.length_map, len], small, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    exact fit k hk
  · unfold q at *
    omega

private theorem tail_allocation {n : Nat} (s : Setup c R d u v E p L)
    (ha : a ∈ E) (A : Nat) (pos : 0 < n) (le : n ≤ H c L t) :
    ∃ (base : Row m) (l : Fin m), l ∈ L ∧ 0 < base l ∧
      (∀ k ∈ L, base k ≤ min (c k) t) ∧ base a = A ∧ (L.map base).sum = n := by
  obtain ⟨z, sum, fit, _⟩ := allocate_zeros s.ld (fun i => min (c i) t) n le
  let base : Row m := fun i => if i = a then A else z i
  have same (i) (hi : i ∈ L) : base i = z i := by
    have ne : i ≠ a := fun e => s.disj ha (e ▸ hi)
    simp [base, ne]
  have total : (L.map base).sum = n := by rw [List.map_congr_left same, sum]
  have exists_pos : ∃ l ∈ L, 0 < base l := by
    apply Classical.byContradiction
    intro none
    have all (i) (hi : i ∈ L) : base i = 0 := by
      have no : ¬0 < base i := fun h => none ⟨i, hi, h⟩
      omega
    rw [List.map_congr_left (g := fun _ => 0) all] at total
    simp [List.map_const', List.sum_replicate_nat] at total
    omega
  obtain ⟨l, hl, positive⟩ := exists_pos
  refine ⟨base, l, hl, positive, ?_, by simp [base], total⟩
  intro i hi
  rw [same i hi]
  exact fit i hi

theorem prepare (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (excess : K c v b h < J R u) :
    ∃ g D, Plan c R u v E p L a b h A t g D := by
  let G := rest E a b h
  let δ := J R u - K c v b h
  let lsum := min δ (H c L t)
  have bound := n.bound s
  have gp := n.g_pos s
  have hp := n.h_pos s
  have tp := n.pos
  have first : 0 < lsum := by unfold lsum δ; omega
  have free : δ - lsum < G.length * t := by
    have := Nat.mul_pos gp tp
    unfold lsum δ G
    omega
  have nd : G.Nodup := rest_nd s.nd a b h
  obtain ⟨D, q, len, low, ordinary, sum⟩ := ordinary_replies nd gp free
  obtain ⟨base, l, tail, pos, fit, keep, total⟩ :=
    tail_allocation (t := t) s n.ha A first (Nat.min_le_right ..)
  have mass : D.sum + q + K c v b h + (L.map base).sum = J R u := by
    rw [sum, total]
    unfold lsum δ
    omega
  have noP : p ∉ G := fun h => s.mp ((mem_rest s.nd).mp h).1
  have noA : a ∉ G := fun h => ((mem_rest s.nd).mp h).2.1 rfl
  have fixedND : (p :: G).Nodup := List.nodup_cons.mpr ⟨noP, nd⟩
  by_cases mobile : A ≤ t + 1
  · have allND : (a :: p :: G).Nodup :=
      List.nodup_cons.mpr ⟨by simp [noA, s.ep n.ha], fixedND⟩
    let g : Schedule m := ⟨a :: p :: G, A :: D, t + 1, q, l, b, h, K c v b h,
      base, allND, by simp only [List.length_cons]; omega⟩
    exact ⟨g, D, rfl, rfl, rfl, rfl, low, ordinary, tail, pos, fit, keep, mass,
      .inl ⟨mobile, rfl, rfl⟩⟩
  · let g : Schedule m := ⟨p :: G, D, t + 1, q, l, b, h, K c v b h,
      base, fixedND, by simp only [List.length_cons]; omega⟩
    exact ⟨g, D, rfl, rfl, rfl, rfl, low, ordinary, tail, pos, fit, keep, mass,
      .inr ⟨by omega, rfl, rfl⟩⟩

namespace Plan

variable (plan : Plan c R u v E p L a b h A t g D)
include plan

theorem member (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    {k : Fin m} (hk : k ∈ g.pool) :
    k ∈ p :: E ∧ k ≠ b ∧ k ≠ h ∧ t + 1 ≤ c k := by
  have whereK : k = p ∨ k = a ∨ k ∈ rest E a b h := by
    rcases plan.form with ⟨_, eq, _⟩ | ⟨_, eq, _⟩
    · rw [eq, List.mem_cons, List.mem_cons] at hk
      exact hk.elim (fun e => .inr (.inl e)) (fun rest =>
        rest.elim Or.inl (fun h => .inr (.inr h)))
    · rw [eq, List.mem_cons] at hk
      exact hk.imp_right Or.inr
  rcases whereK with rfl | rfl | inG
  · exact ⟨List.mem_cons_self, (s.ep n.hb).symm, (s.ep n.hh).symm, n.room⟩
  · exact ⟨List.mem_cons_of_mem _ n.ha, n.ab, n.ah, Nat.le_trans n.room (s.high _ n.ha)⟩
  obtain ⟨he, _, kb, kh⟩ := (mem_rest s.nd).mp inG
  exact ⟨List.mem_cons_of_mem _ he, kb, kh, Nat.le_trans n.room (s.high k he)⟩

theorem fixed (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (big : t + 1 < A) : a ∉ g.pool := by
  rcases plan.form with ⟨small, _, _⟩ | ⟨_, pool, _⟩
  · omega
  rw [pool, List.mem_cons, not_or]
  exact ⟨s.ep n.ha, fun ha => ((mem_rest s.nd).mp ha).2.1 rfl⟩

theorem size (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t) :
    d ≤ g.pool.length + 1 ∧ (¬ t + 1 < A → d ≤ g.pool.length) := by
  have := n.len s
  rcases plan.form with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;>
    simp only [eq, List.length_cons] <;> omega

end Plan

#print axioms prepare
#print axioms Plan.member
#print axioms Plan.size

end Transfers.Batch.Delta
