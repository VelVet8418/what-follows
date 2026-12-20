import BKeyEnds

/-!
# Starting the mass rule from a normal layout

In addition to p and the tail donor j, use a list X of ordinary positions
and, when it fits, the movable companion. An optional zero requirement can
reserve one of two positions in X. Initially one of them must be zero.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c z : Row m} {R d A t : Nat} {u v : Int}
variable {E L V X : List (Fin m)} {a j b h p w w' : Fin m} {held : Bool}

def zone (a j p : Fin m) (X : List (Fin m)) (A t : Nat) : List (Fin m) :=
  if A ≤ t + 1 then a :: j :: p :: X else j :: p :: X

theorem mem_zone {i : Fin m} :
    i ∈ zone a j p X A t ↔ (A ≤ t + 1 ∧ i = a) ∨ i = j ∨ i = p ∨ i ∈ X := by
  by_cases small : A ≤ t + 1 <;> simp [zone, small]

theorem zone_length (a j p : Fin m) (X : List (Fin m)) (A t : Nat) :
    (zone a j p X A t).length = X.length + 2 + due (decide (A ≤ t + 1)) 1 := by
  by_cases small : A ≤ t + 1 <;> simp [zone, small]

private def emptyAt (V : List (Fin m)) (z : Row m) : Row m :=
  fun k => if k ∈ V then 0 else z k

private theorem empty_mass (nd : V.Nodup) (z : Row m) :
    total (emptyAt V z) + (V.map z).sum = total z := by
  have blank : V.map (emptyAt V z) = V.map (fun _ => 0) :=
    List.map_congr_left fun k hk => by simp [emptyAt, hk]
  have off : ∀ k ∈ (List.finRange m).filter (fun k => !decide (k ∈ V)),
      emptyAt V z k = z k := by
    intro k hk
    have miss : k ∉ V := by simpa using hk
    simp [emptyAt, miss]
  rw [total_eq_partial_add nd, total_eq_partial_add nd z, blank, List.map_congr_left off]
  simp [List.map_const', List.sum_replicate_nat, Nat.add_comm]

private theorem free_capacity (fit : ∀ i ∈ X, t + 1 ≤ c i)
    (small : ∀ k ∈ X, z k ≤ t) (need : held = true → w ∈ X ∧ z w = 0) :
    (X.map z).sum + due held t ≤ H c X t := by
  have le (i) (hi : i ∈ X) : z i ≤ min (c i) t := by
    have := fit i hi
    have := small i hi
    omega
  cases held with
  | false => exact mass_sum_le le
  | true =>
    obtain ⟨hw, zero⟩ := need rfl
    have rest : ((X.erase w).map z).sum ≤ H c (X.erase w) t :=
      mass_sum_le fun k hk => le k (List.mem_of_mem_erase hk)
    have cap : H c X t = min (c w) t + H c (X.erase w) t :=
      list_mass (fun k => min (c k) t) hw
    have := fit w hw
    rw [list_mass z hw, zero, due_yes, cap]
    omega

/-- The normal layout supplies the starting mass. Only the two specified
    zero candidates use any information beyond the bounds on X. -/
theorem start (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (layout : Layout c R v p L a b h A t z)
    (hj : j ∈ L) (room : z j < min (c j) t)
    (nd : X.Nodup) (sub : X ⊆ E) (ma : a ∉ X)
    (size : 1 + due held 1 ≤ X.length)
    (mark : held = true → w ≠ w' ∧ w ∈ X ∧ w' ∈ X ∧ z w = 0)
    (plain : held = false → w = w') :
    ∃ r, Plays (zone a j p X A t) r
      (fun x y => ∃ l, Ends c z R u (zone a j p X A t) a w w' l A t x y) := by
  let V := zone a j p X A t
  let mobile := decide (A ≤ t + 1)
  let r := emptyAt V z
  let S := t + 1 + z j + (X.map z).sum
  have aj : a ≠ j := fun e => s.outside hj (e ▸ n.ha)
  have ap := s.ep n.ha
  have mj : j ∉ X := fun e => s.outside hj (sub e)
  have mp : p ∉ X := fun e => s.mp (sub e)
  have jp := s.lp hj
  have ndV : V.Nodup := by
    by_cases small : A ≤ t + 1 <;> simp [V, zone, small, nd, ma, mj, mp, ap, aj, jp]
  have ju : j ∈ V := mem_zone.mpr (.inr (.inl rfl))
  have subV : X ⊆ V := fun _ hk => mem_zone.mpr (.inr (.inr (.inr hk)))
  have high (k) (hk : k ∈ E) : t + 1 ≤ c k := Nat.le_trans n.room (s.high _ hk)
  have limits : Limits c u V j A t := by
    refine ⟨s.pos, ?_, n.order, n.pos, n.cap⟩
    intro i hi ne
    rcases mem_zone.mp hi with ⟨_, rfl⟩ | rfl | rfl | e
    · exact high _ n.ha
    · contradiction
    · exact n.room
    · exact high _ (sub e)
  have board : Board c z V V r :=
    ⟨ndV, .refl _, fun k => by
      by_cases e : k ∈ V
      · simp [r, emptyAt, e]
      · simpa [r, emptyAt, e] using layout.hx.1 k,
     fun k hk => by simp [r, emptyAt, hk], fun k hk => by simp [r, emptyAt, hk]⟩
  have marked : Mark j w w' V r held := by
    refine ⟨?_, fun e => .inl (plain e)⟩
    intro live
    obtain ⟨ne, hw, hw', _⟩ := mark live
    exact ⟨ne, subV hw, subV hw', fun e => mj (e ▸ hw), fun e => mj (e ▸ hw')⟩
  have len : V.length = X.length + 2 + due mobile 1 := zone_length ..
  have owner : Companion V V r a j a A t mobile held := by
    constructor
    · intro live
      have fits : A ≤ t + 1 := of_decide_eq_true live
      rw [live, due_yes] at len
      rw [ite_eq_left ju]
      exact ⟨fits, by omega⟩
    · intro done
      have large : ¬ A ≤ t + 1 := fun e => by simp [mobile, e] at done
      have miss : a ∉ V := by simp [V, mem_zone, large, aj, ap, ma]
      exact ⟨miss, (board.off a miss).trans layout.xa, .inl rfl, fun _ => rfl⟩
    · intro k hk
      by_cases mem : k ∈ V
      · rw [board.blank k mem]
        omega
      have ka : k ≠ a := by
        rcases hk with live | ne
        · intro e
          exact mem (mem_zone.mpr (.inl ⟨of_decide_eq_true live, e⟩))
        · exact ne
      have kp : k ≠ p := fun e => mem (mem_zone.mpr (.inr (.inr (.inl e))))
      rw [board.off k mem]
      exact layout.small k kp ka
  have assigned : (V.map z).sum = S + due mobile A := by
    by_cases small : A ≤ t + 1 <;>
      simp [S, V, zone, mobile, small, layout.xa, layout.xp] <;> omega
  have mass : total r + S + due mobile A = R := by
    rw [Nat.add_assoc, ← assigned]
    exact (empty_mass ndV z).trans layout.hx.2
  have capacity : H c V t = H c X t + t + min (c j) t + due mobile t := by
    have := high a n.ha
    have := n.room
    by_cases small : A ≤ t + 1 <;> simp [V, zone, H, mobile, small] <;> omega
  have available : (X.map z).sum + due held t ≤ H c X t := by
    apply free_capacity (w := w) (fun k hk => high k (sub hk))
    · intro k hk
      exact layout.small _ (s.ep (sub hk)) (fun e => ma (e ▸ hk))
    · intro live
      obtain ⟨_, hw, _, hz⟩ := mark live
      exact ⟨hw, hz⟩
  have st : State c z R V V a j w w' a A t S mobile held r :=
    ⟨board, marked, owner, mass, by unfold S; omega, .inr (by unfold S; omega)⟩
  exact ⟨r, st.play limits (show 2 ≤ V.length by omega)⟩

#print axioms start

end Transfers.Batch.Key
