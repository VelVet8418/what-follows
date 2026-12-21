import GatesReserve

/-!
# One follow-up must work on every row with the prescribed first replies
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {q : List (Fin m)} {a b g h k l : Fin m}

structure Branch (s : Board m) (q Q : List (Fin m)) (x : Row m) : Prop where
  inc : q ⊆ Q
  short : Q.length < s.price
  cert : ∀ y, s.Good y → Agree q y x → s.Forces y Q

def Short (s : Board m) (q : List (Fin m)) :=
  ∀ x, s.Good x → ∃ Q, s.Branch q Q x

def Need (x : Row m) (Q : List (Fin m)) := ∀ i, 2 ≤ x i → i ∈ Q

theorem Branch.seen (r : s.Branch q Q x) (p : s.Good y)
    (same : Agree q y x) (hi : i ∈ Q) (pos : 0 < y i) : Need y Q :=
  fun _ big => p.seen (r.cert _ p same) r.short pos hi big

theorem Branch.pair {z : Row m} (r : s.Branch q Q x)
    (p : s.Good y) (p' : s.Good z) (same : Agree q y x) (same' : Agree q z x)
    (pos : 0 < y i) (big : 2 ≤ z i) (hit : 0 < y j) (miss : z j = 0) : Need y Q :=
  fun _ n => p.partner (r.cert _ p same) r.short p' (r.cert _ p' same') pos big hit miss n

theorem needB (hg : g ∈ s.G) (hj : j ∈ s.O) (need : Need (s.rowB g j) Q) :
    s.B ⊆ Q ∧ g ∈ Q ∧ j ∈ Q :=
  ⟨fun i hi => need _ (by rw [atB hi]; omega),need _ (by rw [atG hg]; decide),
    need _ (by rw [atO hj]; decide)⟩

theorem needV (hb : b ∈ s.B) (ha : a ∈ s.A) (need : Need (s.rowV b a) Q) :
    s.G ⊆ Q ∧ a ∈ Q :=
  ⟨fun g hg => need _ (by rw [gateV hb hg]; decide),need _ (by rw [atV ha]; omega)⟩

theorem needA (hj : j ∈ s.tail) (need : Need (s.rowA a j) Q) : s.A ⊆ Q :=
  fun _ hi => need _ (bigA hj hi)

theorem Branch.over (r : s.Branch q Q x) (a : s.A ⊆ Q)
    (p : s.side ⊆ Q) (o : s.O ⊆ Q) : False := by
  have sub : s.active ⊆ Q := List.append_subset.mpr ⟨core_sub a p,o⟩
  have bound := s.ndActive.length_le_of_subset sub
  rw [s.lenActive,cost] at bound
  have short := r.short
  unfold price at short
  omega

theorem Branch.too_many (r : s.Branch q Q x) (p : s.side ⊆ Q)
    (t : s.tail ⊆ Q) : False := by
  have nd := paired s.ndP s.ndT (fun _ hp ht => s.tp ht hp)
  have le := nd.length_le_of_subset (List.append_subset.mpr ⟨p,t⟩)
  rw [List.length_append,s.lenP,tail,List.length_append] at le
  have short := r.short
  unfold price depth at short
  omega

theorem Branch.spare (r : s.Branch q Q x) (a : s.A ⊆ Q)
    (o : s.O ⊆ Q) (ip : i ∈ s.side) (seen : i ∈ q) : ∃ j ∈ s.L, j ∉ Q := by
  have nd := paired s.ndA s.ndT (fun _ ha ht => s.ta ht ha)
  have miss : i ∉ s.A ++ s.tail := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact s.ap h ip
    exact s.tp h ip
  obtain ⟨j,hj,hole⟩ := untouched (Q := Q) (List.nodup_cons.mpr ⟨miss,nd⟩) (by
    rw [List.length_cons,List.length_append,s.lenA,tail,List.length_append]
    have short := r.short
    unfold price depth at short
    omega)
  have ji : j ≠ i := fun e => hole (e.symm ▸ r.inc seen)
  have part := (List.mem_cons.mp hj).resolve_left ji
  have mem := (List.mem_append.mp part).resolve_left (fun h => hole (a h))
  exact ⟨j,(s.in_tail.mp mem).resolve_left (fun h => hole (o h)),hole⟩

theorem not_all (h : ¬X ⊆ q) : ∃ i ∈ X, i ∉ q := by
  apply Classical.byContradiction
  intro no
  exact h fun {i} hi => Decidable.byContradiction fun e => no ⟨i,hi,e⟩

theorem short_first {d : Nat} (ok : TwoBatchAtMost s.c s.R s.answer d)
    (small : d < s.price) : ∃ q, s.Short q := by
  obtain ⟨q,branches⟩ := two_batch_iff.mp ok
  refine ⟨q,?_⟩
  intro x p
  obtain ⟨u,len,good⟩ := branches x p.ok
  refine ⟨q ++ u,fun _ h => List.mem_append.mpr (.inl h),
    by rw [List.length_append]; omega,?_⟩
  intro y hy first z hz same
  have same' : Agree q z x := fun i h =>
    (same i (List.mem_append.mpr (.inl h))).symm.trans (first i h)
  have eq := good y z hy.ok hz first same' (fun i h => same i (List.mem_append.mpr (.inr h)))
  exact eq.symm.trans hy.yes

#print axioms Branch.pair
#print axioms Branch.spare
#print axioms short_first

end Transfers.Gates.Board
