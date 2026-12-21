import GapBoard

/-!
# The ledger with two columns of capacity three

Let n be one less than the common rank. The five blocks occur in
capacity order. Keep the number of unit columns independent of n.
-/

namespace Transfers.Gates

open Gap

variable {m : Nat} {X Y : List (Fin m)} {i : Fin m} {x : Row m}

structure Board (m : Nat) where
  n : Nat
  B : List (Fin m)
  A : List (Fin m)
  G : List (Fin m)
  O : List (Fin m)
  L : List (Fin m)
  c : Row m
  large : 2 ≤ n
  lenB : B.length = n - 1
  lenA : A.length = n
  lenG : G.length = 2
  lenO : n ≤ O.length
  lenL : 1 ≤ L.length
  order : (B ++ A ++ G ++ O ++ L).Perm (List.finRange m)
  cb : ∀ i ∈ B, c i = n + 4
  ca : ∀ i ∈ A, c i = n + 3
  cg : ∀ i ∈ G, c i = 3
  co : ∀ i ∈ O, c i = 2
  cl : ∀ i ∈ L, c i = 1

theorem paired (nx : X.Nodup) (ny : Y.Nodup)
    (apart : ∀ i ∈ X, i ∉ Y) : (X ++ Y).Nodup := by
  refine List.nodup_append.mpr ⟨nx,ny,?_⟩
  rintro i hi _ hj rfl
  exact apart i hi hj

theorem mass_eq (nx : X.Nodup) (ny : Y.Nodup) (sub : X ⊆ Y)
    (le : Y.length ≤ X.length) (x : Row m) :
    (X.map x).sum = (Y.map x).sum :=
  Nat.le_antisymm (mass_sub nx sub x) (mass_sub ny (reverse_sub nx sub le) x)

theorem remaining {a : Fin m} (ha : a ∈ X) (nd : X.Nodup) (len : 2 ≤ X.length) :
    ∃ b ∈ X, b ≠ a := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil (X.erase a)
    (List.ne_nil_of_length_pos (by rw [List.length_erase_of_mem ha]; omega))
  exact ⟨b,List.mem_of_mem_erase hb,fun e => nd.not_mem_erase (e ▸ hb)⟩

namespace Board
variable (s : Board m)

def core := s.B ++ s.A ++ s.G
def side := s.B ++ s.G
def tail := s.O ++ s.L
def active := s.core ++ s.O
def S := s.n * (s.n + 3)
def R := s.S + 1
def depth := s.O.length + s.n + 1
def cost := s.depth + s.n
def price := s.depth + min s.n s.L.length

noncomputable def answer := voteN s.c (s.n + 1) (s.n + 1) (↑s.S) (↑(s.S + 1))
abbrev OK (x : Row m) := Feasible s.c s.R x
abbrev Yes (x : Row m) := s.answer x = true

theorem yes_iff : s.Yes x ↔ AboveN x (s.n + 1) (↑s.S) ∧
    AboveN (other s.c x) (s.n + 1) (↑(s.S + 1)) := voteN_true

theorem perm : (s.core ++ s.tail).Perm (List.finRange m) := by
  simpa only [core,tail,List.append_assoc] using s.order

theorem nd : (s.core ++ s.tail).Nodup := s.perm.symm.nodup (List.nodup_finRange m)
theorem ndC : s.core.Nodup := (List.nodup_append.mp s.nd).1
theorem ndT : s.tail.Nodup := (List.nodup_append.mp s.nd).2.1
theorem ndB : s.B.Nodup := (List.nodup_append.mp (List.nodup_append.mp s.ndC).1).1
theorem ndA : s.A.Nodup := (List.nodup_append.mp (List.nodup_append.mp s.ndC).1).2.1
theorem ndG : s.G.Nodup := (List.nodup_append.mp s.ndC).2.1
theorem ndO : s.O.Nodup := (List.nodup_append.mp s.ndT).1
theorem ndL : s.L.Nodup := (List.nodup_append.mp s.ndT).2.1
theorem ndActive : s.active.Nodup :=
  (List.nodup_append.mp (s.order.symm.nodup (List.nodup_finRange m))).1

theorem lenC : s.core.length = 2 * s.n + 1 := by
  simp [core,s.lenB,s.lenA,s.lenG]
  have := s.large
  omega

theorem lenP : s.side.length = s.n + 1 := by
  rw [side,List.length_append,s.lenB,s.lenG]
  have := s.large
  omega

theorem lenActive : s.active.length = s.cost := by
  rw [active,List.length_append,s.lenC,cost,depth]
  omega

theorem size : m = s.cost + s.L.length := by
  have h := s.order.length_eq
  change (s.active ++ s.L).length = _ at h
  rwa [List.length_append,s.lenActive,List.length_finRange,eq_comm] at h

theorem cover (i : Fin m) : i ∈ s.core ∨ i ∈ s.tail :=
  List.mem_append.mp (s.perm.mem_iff.mpr (List.mem_finRange i))

theorem in_core : i ∈ s.core ↔ i ∈ s.B ∨ i ∈ s.A ∨ i ∈ s.G := by simp [core]
theorem in_tail : i ∈ s.tail ↔ i ∈ s.O ∨ i ∈ s.L := List.mem_append
theorem in_side : i ∈ s.side ↔ i ∈ s.B ∨ i ∈ s.G := List.mem_append
theorem split : i ∈ s.core ↔ i ∈ s.side ∨ i ∈ s.A := by
  simp only [s.in_core,s.in_side]
  exact ⟨fun h => h.elim (fun b => .inl (.inl b))
    (fun ag => ag.elim Or.inr (fun g => .inl (.inr g))),
    fun h => h.elim (fun bg => bg.elim Or.inl (fun g => .inr (.inr g)))
    (fun a => .inr (.inl a))⟩

theorem ab (ha : i ∈ s.A) (hb : i ∈ s.B) : False := by
  have := s.ca i ha
  have := s.cb i hb
  omega

theorem ag (ha : i ∈ s.A) (hg : i ∈ s.G) : False := by
  have := s.ca _ ha
  have := s.cg _ hg
  have := s.large
  omega

theorem bg (hb : i ∈ s.B) (hg : i ∈ s.G) : False := by
  have := s.cb _ hb
  have := s.cg _ hg
  omega

theorem ap (ha : i ∈ s.A) (hp : i ∈ s.side) : False :=
  (s.in_side.mp hp).elim (s.ab ha) (s.ag ha)

theorem ndP : s.side.Nodup := paired s.ndB s.ndG (fun _ => s.bg)
theorem capC (h : i ∈ s.core) : 3 ≤ s.c i ∧ s.c i ≤ s.n + 4 := by
  rcases s.in_core.mp h with h | h | h
  · rw [s.cb _ h]; omega
  · rw [s.ca _ h]; omega
  · rw [s.cg _ h]; omega

theorem capT (h : i ∈ s.tail) : 1 ≤ s.c i ∧ s.c i ≤ 2 := by
  rcases s.in_tail.mp h with h | h
  · rw [s.co _ h]; omega
  · rw [s.cl _ h]; omega

theorem cap (i : Fin m) : 0 < s.c i ∧ s.c i ≤ s.n + 4 := by
  rcases s.cover i with h | h
  · have := s.capC h; omega
  · have := s.capT h; omega

theorem tc (ht : i ∈ s.tail) (hc : i ∈ s.core) : False := by
  have := s.capT ht
  have := s.capC hc
  omega

theorem ta (ht : i ∈ s.tail) : i ∉ s.A := fun a => s.tc ht (s.split.mpr (.inr a))
theorem tp (ht : i ∈ s.tail) : i ∉ s.side := fun p => s.tc ht (s.split.mpr (.inl p))
theorem tb (ht : i ∈ s.tail) : i ∉ s.B := fun b => s.tp ht (s.in_side.mpr (.inl b))
theorem tg (ht : i ∈ s.tail) : i ∉ s.G := fun g => s.tp ht (s.in_side.mpr (.inr g))

theorem sizes : (s.n - 1) * (s.n + 4) + 4 = s.S := by
  have e : s.n * (s.n + 4) = s.S + s.n := Nat.mul_succ _ _
  have t : (s.n - 1 + 1) * (s.n + 4) = s.n * (s.n + 4) := by
    rw [show s.n - 1 + 1 = s.n by have := s.large; omega]
  rw [Nat.succ_mul] at t
  omega

theorem massA : (s.A.map s.c).sum = s.S := (mass_const s.ca).trans (by rw [s.lenA]; rfl)
theorem massB : (s.B.map s.c).sum + 4 = s.S := by
  rw [mass_const s.cb,s.lenB,s.sizes]
theorem massG : (s.G.map s.c).sum = 6 := (mass_const s.cg).trans (by rw [s.lenG])
theorem massP : (s.side.map s.c).sum = s.S + 2 := by
  rw [side,List.map_append,List.sum_append,s.massG]
  have := s.massB
  omega
theorem massC : (s.core.map s.c).sum = s.S + s.S + 2 := by
  simp only [core,List.map_append,List.sum_append,s.massA,s.massG]
  have := s.massB
  omega

theorem someB : ∃ b, b ∈ s.B := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by rw [s.lenB]; have := s.large; omega))
theorem someA : ∃ a, a ∈ s.A := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by rw [s.lenA]; have := s.large; omega))
theorem someG : ∃ g, g ∈ s.G := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by rw [s.lenG]; decide))
theorem someO : ∃ j, j ∈ s.O := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos (by have := s.lenO; have := s.large; omega))
theorem someL : ∃ j, j ∈ s.L := List.exists_mem_of_ne_nil _
  (List.ne_nil_of_length_pos s.lenL)

end Board

#print axioms Board.massC
#print axioms Board.size

end Transfers.Gates
