import BJumpOther

/-!
# Realizing a normal configuration

First move the companion to a free column of E if necessary. Then
assign the larger peak to that column, the smaller peak plus one to
the boundary p and the old donor value minus one to the tail.
-/

namespace Transfers.Batch.JumpRule

variable {m : Nat} {c z : Row m} {R d : Nat} {u v : Int}
  {E L : List (Fin m)} {p i j a b h : Fin m}

private theorem locate (s : Setup c R d u v E p L) (jump : Jump c R u E z i j a)
    (pass : v < (↑(other c z b + other c z h) : Int))
    (strict : z i < z a → a ≠ b ∧ a ≠ h) :
    ∃ g r, g ∈ E ∧ g ≠ b ∧ g ≠ h ∧ Jump c R u E r i j g ∧
      r g = z a ∧ r i = z i ∧ v < (↑(other c r b + other c r h) : Int) ∧
      (a ∈ E → a ≠ b → a ≠ h → g = a) := by
  by_cases stay : a ∈ E ∧ a ≠ b ∧ a ≠ h
  · exact ⟨a, z, stay.1, stay.2.1, stay.2.2, jump, rfl, rfl, pass, fun _ _ _ => rfl⟩
  obtain ⟨g, hg, gb, gh⟩ := fresh s b h
  have ga : g ≠ a := by
    intro eq
    subst g
    exact stay ⟨hg, gb, gh⟩
  have gi : g ≠ i := fun eq => jump.mi (eq ▸ hg)
  have gj : g ≠ j := fun eq => jump.mj (eq ▸ hg)
  have small := jump.small g gi ga
  have fit : z a ≤ c g := by
    by_cases ha : a ∈ E
    · have le : z a ≤ z i := Nat.le_of_not_gt (fun lt => stay ⟨ha, strict lt⟩)
      exact Nat.le_trans le (Nat.le_trans (Nat.le_of_lt jump.room) (s.dom g hg i jump.mi))
    · exact Nat.le_trans (jump.hz.1 a) (s.dom g hg a ha)
  have fits : z g ≤ c a := Nat.le_trans (Nat.le_min.mp small).2 (jump.hz.1 a)
  obtain ⟨r, hr, ra, rg, off⟩ := fill_pair (r := z) jump.hz
    (show [a, g].Nodup by simp [ga.symm]) (List.Perm.refl [a, g])
    (fun _ _ => rfl) (by simp) fits fit (by simp [Nat.add_comm])
  have ri := off i jump.ai.symm gi.symm
  have rj := off j jump.aj.symm gj.symm
  have le (k) (kg : k ≠ g) : r k ≤ z k := by
    by_cases ka : k = a
    · subst k
      rw [ra]
      exact (Nat.le_min.mp small).2
    · exact Nat.le_of_eq (off k ka kg)
  have newJump : Jump c R u E r i j g := by
    refine ⟨hr, jump.mi, jump.mj, jump.ij, gi, gj, by rw [rj]; exact jump.pos,
      by rw [ri]; exact jump.room, by rw [ri, rg]; exact jump.cap, ?_⟩
    intro k ki kg
    rw [ri, rg]
    by_cases ka : k = a
    · subst k
      rw [ra]
      exact small
    · exact Nat.le_trans (le k kg) (jump.small k ki ka)
  refine ⟨g, r, hg, gb, gh, newJump, rg, ri, ?_,
    fun ha ab ah => False.elim (stay ⟨ha, ab, ah⟩)⟩
  exact Int.lt_of_lt_of_le pass (Int.ofNat_le.mpr (Nat.add_le_add
    (Nat.sub_le_sub_left (le b gb.symm) (c b))
    (Nat.sub_le_sub_left (le h gh.symm) (c h))))

private theorem ready (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (jump : Jump c R u E z i j a) (ha : a ∈ E) (hb : b ∈ E) (hh : h ∈ E)
    (ab : a ≠ b) (ah : a ≠ h) (bh : b ≠ h)
    (pass : v < (↑(other c z b + other c z h) : Int)) :
    Normal c R u v E p L a b h (max (z a) (z i)) (min (z a) (z i)) := by
  have small := jump.small j jump.ij.symm jump.aj.symm
  have pos := jump.pos
  have positions : ∃ l ∈ L, z p + z l = z i + z j ∧
      z i + 1 ≤ c p ∧ z j ≤ c l ∧ (i = p ∨ i = l) := by
    rcases bd with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact ⟨j, hj, rfl, jump.room, jump.hz.1 j, .inl rfl⟩
    · have := jump.room
      exact ⟨i, hi, Nat.add_comm _ _, Nat.le_trans jump.room (s.low i hi), by omega, .inr rfl⟩
  obtain ⟨l, hl, sum, room, fits, where_i⟩ := positions
  have ap := s.ep ha
  have al : a ≠ l := fun eq => s.disj ha (eq ▸ hl)
  have pl := (s.lp hl).symm
  have fit : max (z a) (z i) ≤ c a := by
    have := jump.hz.1 a
    have := Nat.le_trans jump.room (s.dom a ha i jump.mi)
    omega
  have room' : min (z a) (z i) + 1 ≤ c p := by omega
  have cap := jump.cap
  refine ⟨⟨ha, hb, hh, ab, ah, bh, by omega, by omega, by omega, fit, room'⟩, ?_⟩
  let r : Row m := fun k => if k = l then z j - 1 else z k
  have off (k) (hk : k ∉ [a, p, l]) : r k = z k := by
    have kl : k ≠ l := fun eq => hk (by simp [eq])
    simp [r, kl]
  have last (k) (hk : k ∈ [l]) : r k ≤ c k := by
    obtain rfl := List.mem_singleton.mp hk
    simp [r]
    omega
  obtain ⟨x, hx, xa, xp, keep⟩ := fill_pair jump.hz
    (show [a, p, l].Nodup by simp [ap, al, pl]) (List.Perm.refl [a, p, l]) off last
    fit room' (by simp [r]; omega)
  have xl : x l = z j - 1 := by rw [keep l al.symm pl.symm]; simp [r]
  have fixed (k) (hk : k ∈ E) (ka : k ≠ a) : x k = z k := by
    have kl : k ≠ l := fun eq => s.disj hk (eq ▸ hl)
    rw [keep k ka (s.ep hk)]
    simp [r, kl]
  refine ⟨x, hx, xa, xp, ?_, ?_, l, hl, by omega⟩
  · intro k kp ka
    by_cases kl : k = l
    · subst k
      omega
    have ki : k ≠ i := by
      rcases where_i with rfl | rfl
      · exact kp
      · exact kl
    have := jump.small k ki ka
    rw [keep k ka kp]
    simp [r, kl]
    omega
  · unfold other at pass ⊢
    rw [fixed b hb ab.symm, fixed h hh ah.symm]
    exact pass

theorem place (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (jump : Jump c R u E z i j a) (hb : b ∈ E) (hh : h ∈ E) (bh : b ≠ h)
    (pass : v < (↑(other c z b + other c z h) : Int))
    (strict : z i < z a → a ≠ b ∧ a ≠ h) :
    ∃ g, Normal c R u v E p L g b h (max (z a) (z i)) (min (z a) (z i)) ∧
      (a ∈ E → a ≠ b → a ≠ h → g = a) ∧ (a ∈ E → z i < z a → g = a) := by
  obtain ⟨g, r, hg, gb, gh, newJump, rg, ri, test, stay⟩ := locate s jump pass strict
  have result := ready s bd newJump hg hb hh gb gh bh test
  rw [rg, ri] at result
  exact ⟨g, result, stay, fun ha lt => stay ha (strict lt).1 (strict lt).2⟩

#print axioms place

end Transfers.Batch.JumpRule
