import GatesCover

/-!
# Ask one column, then choose between two blocks
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {b : Fin m}

def first (s : Board m) (b : Fin m) (k : Nat) :=
  if k = 0 then s.A else s.side.erase b

def last (s : Board m) (b : Fin m) (k : Nat) (a : List Nat) :=
  if k = 0 then
    if a.sum + 1 = s.S then s.O else s.side.erase b
  else
    if k + a.sum + 2 = s.R then s.O else s.A

def route (s : Board m) (b : Fin m) (x : Row m) :=
  b :: (s.first b (x b) ++ s.last b (x b) ((s.first b (x b)).map x))

theorem length_route (hb : b ∈ s.B) (x : Row m) : (s.route b x).length ≤ s.depth := by
  have hp := s.in_side.mpr (.inl hb)
  have len : (s.side.erase b).length = s.n := by
    rw [List.length_erase_of_mem hp,s.lenP,Nat.add_sub_cancel]
  have := s.lenO
  unfold route first last depth
  split <;> split <;> rw [List.length_cons,List.length_append] <;>
    simp only [len,s.lenA] <;> omega

theorem put_back (b : Fin m) (r : b ∈ Q) (rest : s.side.erase b ⊆ Q) : s.side ⊆ Q := by
  intro i hi
  by_cases eq : i = b
  · rw [eq]; exact r
  exact rest ((List.mem_erase_of_ne eq).mpr hi)

theorem route_zero (hb : b ∈ s.B) (hx : s.OK x) (yes : s.Yes x) (zero : x b = 0) :
    s.Forces x (s.route b x) := by
  unfold route first last
  simp only [zero,↓reduceIte]
  by_cases gap : (s.A.map x).sum + 1 = s.S
  · rw [ite_eq_left gap]
    rcases shape hx yes with a | u | z
    · exact forceA hx yes a
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))) gap
    · have := u.1 b hb; omega
    exact False.elim (z.2.2.1 gap)
  rw [ite_eq_right gap]
  have incl : s.core ⊆ b :: (s.A ++ s.side.erase b) := core_sub
    (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))
    (put_back b List.mem_cons_self
      (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))))
  rcases shape hx yes with a | u | z
  · exact force_lone hx a incl gap
  · have := u.1 b hb; omega
  exact force_full hx yes s.ndC z.1 incl

theorem route_pos (hb : b ∈ s.B) (hx : s.OK x) (yes : s.Yes x) (pos : x b ≠ 0) :
    s.Forces x (s.route b x) := by
  have hp := s.in_side.mpr (.inl hb)
  have notA : ¬s.OuterA x := by
    intro a
    have := a.1
    have := Batch.cell_le_mass x hp
    omega
  unfold route first last
  simp only [pos,↓reduceIte,← Batch.list_mass x hp]
  by_cases gap : (s.side.map x).sum + 2 = s.R
  · rw [ite_eq_left gap]
    rcases (shape hx yes).resolve_left notA with u | z
    · exact forceB hx yes u (put_back b List.mem_cons_self
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h))))
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))
    exact False.elim (z.2.2.2 gap)
  rw [ite_eq_right gap]
  have z := ((shape hx yes).resolve_left notA).resolve_left (fun u => gap u.2.2.1)
  exact force_full hx yes s.ndC z.1 (core_sub
    (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)))
    (put_back b List.mem_cons_self
      (fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h)))))

theorem force_route (hb : b ∈ s.B) (hx : s.OK x) (yes : s.Yes x) :
    s.Forces x (s.route b x) := by
  by_cases zero : x b = 0
  · exact route_zero hb hx yes zero
  exact route_pos hb hx yes zero

#print axioms length_route
#print axioms force_route

end Transfers.Gates.Board
