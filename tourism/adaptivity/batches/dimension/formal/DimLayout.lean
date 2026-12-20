import DimReserve

/-!
# Tables with a single exceptional position in each of Y and J
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


variable {w : Fin m} {n t l : Nat} {S : List (Fin m)}

theorem cells_agree (eq : Agree Q x y) : cells x Q = cells y Q := by
  unfold cells
  rw [List.filter_congr (fun a ha => by rw [eq a ha])]

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem layout (r : Row m) (wy : w ∈ Y) (t l : Nat) :
    ∃ x, Agree O x r ∧ Single x Y w t 0 ∧ Single x J j l 1 := by
  obtain ⟨x,xo,xy,xj⟩ := p.assemble r (fun a => if a = w then t else 0)
    (fun a => if a = j then l else 1)
  exact ⟨x,xo,⟨wy,by simp [xy w wy],fun b hb bw => by simp [xy b hb,bw]⟩,
    ⟨p.jj,by simp [xj j p.jj],fun b hb bj => by simp [xj b hb,bj]⟩⟩

theorem finish {r : Row m} (xo : Agree O x r)
    (sy : Single x Y w t 0) (sj : Single x J j l 1)
    (fit : ∀ a ∈ O, r a ≤ c a) (ty : t ≤ c w) (lj : l ≤ c j)
    (mass : (O.map r).sum + t + l = (O.map z).sum + 2)
    (count : cells r O + (if 0 < t then 1 else 0) + (if 0 < l then 1 else 0) = d + 1) :
    Feasible c R x ∧ cells x O + cells x Y + cells x J = h := by
  have dy := sy.data p.ynd
  have dj := sj.data p.jnd
  simp at dy dj
  have pos := List.length_pos_of_mem p.jj
  constructor
  · apply p.valid
    · intro a ha
      rw [xo a ha]
      exact fit a ha
    · intro a ha
      by_cases aw : a = w
      · rw [aw,sy.atA]
        exact ty
      rw [sy.away a ha aw]
      exact Nat.zero_le _
    · intro a ha
      by_cases aj : a = j
      · rw [aj,sj.atA]
        exact lj
      rw [sj.away a ha aj]
      exact p.lim.pos _
    rw [List.map_congr_left xo,p.mass]
    omega
  rw [cells_agree xo]
  have := p.js
  omega

theorem delayed_table {r : Row m} (ans : Served c z r i O S Q n) (wy : w ∈ Y)
    (large : 2 ≤ c j)
    (config : (t = 1 ∧ l = 0 ∧ n = z i + 1) ∨ (t = 0 ∧ l = 2 ∧ n = z i)) :
    ∃ x, Live c x R h k u v ∧ Agree O x r ∧ Single x Y w t 0 ∧ Single x J j l 1 := by
  obtain ⟨x,xo,sy,sj⟩ := p.layout r wy t l
  have pos := p.lim.pos w
  have mass := ans.mass
  have cnt : cells r O + (if 0 < t then 1 else 0) + (if 0 < l then 1 else 0) = d + 1 := by
    rw [cells_full ans.pos,p.os]
    rcases config with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp
  obtain ⟨hx,num⟩ := p.finish xo sy sj ans.fit (by omega) (by omega) (by omega) cnt
  refine ⟨x,p.live hx num (p.witness hx ?_),xo,sy,sj⟩
  have := p.second
  have := (sy.data p.ynd).1
  omega

end Support

end Transfers.Dimension
