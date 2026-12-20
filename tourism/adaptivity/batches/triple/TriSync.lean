import TriSyncPair

/-!
# Synchronized companion allocations

At low mass both pairs can be made movable. At high mass we select
a shared companion first, when possible. Assigning it the largest
feasible value leaves the same remainder for either of its partners.
-/

namespace Transfers.Triple

variable {m R d t q k : Nat} {c z x y r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}
variable {l t' : Nat} {β : Row m}

namespace Sync

def split (c : Row m) (a : Fin m) (l q : Nat) : Row m :=
  let e := min (c a) (q - (l + 1))
  fun i => if i = a then e else q - e

namespace Pair

variable (w : Pair c R u v E p L D W l q)
include w

theorem movable (small : q ≤ 2 * (l + 1)) :
    ∃ γ, Normal c R u v E p L D W γ l ∧ ∀ i ∈ D, γ i ≤ l + 1 := by
  obtain ⟨γ, sum, limits, _⟩ := allocate_bounded w.nd c (fun _ => l) (fun _ => l + 1) q
    (fun _ _ => Nat.le_succ _)
    (by rw [List.map_const', List.sum_replicate_nat, w.len]; exact w.low)
    (by rw [List.map_const', List.sum_replicate_nat, w.len]; exact small)
  exact ⟨γ,w.realize sum (fun i hi => ⟨(limits i hi).1,
    Nat.le_trans (limits i hi).2 (w.room i hi)⟩),fun i hi => (limits i hi).2⟩

theorem selected (large : 2 * (l + 1) ≤ q) (ha : a ∈ D) :
    Normal c R u v E p L D W (split c a l q) l ∧ ∀ i ∈ D, l + 1 ≤ split c a l q i := by
  obtain ⟨b, rem⟩ := List.length_eq_one_iff.mp (show (D.erase a).length = 1 by
    rw [List.length_erase_of_mem ha, w.len])
  have hb : b ∈ D.erase a := by rw [rem]; exact List.mem_cons_self
  have ne := (w.nd.mem_erase_iff.mp hb).1
  have sum : (D.map (split c a l q)).sum = q := by
    rw [Batch.list_mass _ ha, rem]
    simp [split, ne]
    omega
  have bounds (i) (hi : i ∈ D) : l + 1 ≤ split c a l q i ∧ split c a l q i ≤ c i := by
    have := w.room a ha
    by_cases eq : i = a
    · subst i
      simp [split]
      omega
    have other := (w.nd.mem_erase_iff.mpr ⟨eq,hi⟩)
    rw [rem, List.mem_singleton] at other
    subst i
    have := w.room b (List.mem_of_mem_erase hb)
    have total := w.high
    rw [Batch.list_mass c ha, rem] at total
    simp [split, ne] at total ⊢
    omega
  exact ⟨w.realize sum (fun i hi =>
    ⟨Nat.le_trans (Nat.le_succ _) (bounds i hi).1,(bounds i hi).2⟩),
    fun i hi => (bounds i hi).1⟩

theorem arbitrary (large : 2 * (l + 1) ≤ q) :
    ∃ γ, Normal c R u v E p L D W γ l ∧ ∀ i ∈ D, l + 1 ≤ γ i := by
  have ne : D ≠ [] := by intro e; have := w.len; rw [e] at this; contradiction
  exact ⟨_, w.selected large (List.getLast_mem ne)⟩

end Pair

end Sync

theorem synchronize (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (n' : Normal c R u v E p L B Y β t') :
    ∃ D F γ δ l, Normal c R u v E p L D W γ l ∧ Normal c R u v E p L F Y δ l ∧
      (D ++ W).Perm (E.take 5) ∧ (F ++ Y).Perm (E.take 5) ∧
      (Y.Perm W ∨ ((∀ i ∈ D, l + 1 ≤ γ i) ∧ (∀ i ∈ F, l + 1 ≤ δ i) ∧
        ∀ i ∈ D, i ∈ F → γ i = δ i)) := by
  obtain ⟨D, pd, first⟩ := Sync.prepare s up n
  obtain ⟨F, pf, second⟩ := Sync.prepare s up n'
  let l := Sync.level c p u
  let q := u.toNat - l
  by_cases small : q ≤ 2 * (l + 1)
  · obtain ⟨γ, one, bound⟩ := first.movable small
    obtain ⟨δ, two, _⟩ := second.movable small
    have same := up.unique one two.wd two.lw two.we
      (fun i hi big => False.elim (Nat.not_lt_of_ge (bound i hi) big)) (two.eligible s)
    exact ⟨D,F,γ,δ,l,one,two,pd,pf,.inl same⟩
  have large : 2 * (l + 1) ≤ q := Nat.le_of_lt (Nat.lt_of_not_ge small)
  by_cases shared : ∃ a ∈ D, a ∈ F
  · obtain ⟨a, ad, af⟩ := shared
    obtain ⟨one, high⟩ := first.selected large ad
    obtain ⟨two, high'⟩ := second.selected large af
    exact ⟨D,F,_,_,l,one,two,pd,pf,.inr ⟨high,high',fun _ _ _ => rfl⟩⟩
  obtain ⟨γ, one, high⟩ := first.arbitrary large
  obtain ⟨δ, two, high'⟩ := second.arbitrary large
  exact ⟨D,F,γ,δ,l,one,two,pd,pf,.inr ⟨high,high',
    fun i hd hf => False.elim (shared ⟨i,hd,hf⟩)⟩⟩

#print axioms synchronize

end Transfers.Triple
