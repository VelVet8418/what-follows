import TriJumpList
import TriLists

/-!
# A common count for the two second-row tests

The donor contributes one extra unit to the other row in a joint
crossing. A triple omitting the recipient works at both endpoints
of the marked rule.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

inductive Guard (c z : Row m) (v : Int) (i j : Fin m) (Y : List (Fin m)) : Prop where
  | joint (nd : Y.Nodup) (len : Y.length = 2) (mi : i ∉ Y) (mj : j ∉ Y)
      (order : c i ≤ c j)
      (test : v ≤ (↑(other c z j + (Y.map (other c z)).sum) : Int))
  | marked (nd : Y.Nodup) (len : Y.length = 3) (mi : i ∉ Y)
      (pass : v < (↑(Y.map (other c z)).sum : Int))

theorem Guard.data (guard : Guard c z v i j Y) : Y.Nodup ∧ Y.length ≤ 3 ∧ i ∉ Y := by
  cases guard with
  | joint nd len mi => exact ⟨nd, by omega, mi⟩
  | marked nd len mi => exact ⟨nd, by omega, mi⟩

theorem Guard.improve (guard : Guard c z v i j Y) (jfix : x j = z j)
    (weak : ∀ a ∈ Y, x a ≤ z a) : Guard c x v i j Y := by
  have le := mass_sum_le (U := Y) (x := other c z) (y := other c x)
    (fun a ha => Nat.sub_le_sub_left (weak a ha) _)
  cases guard with
  | joint nd len mi mj order test =>
    apply Guard.joint nd len mi mj order
    have : other c x j = other c z j := by simp [other, jfix]
    omega
  | marked nd len mi pass => exact .marked nd len mi (by omega)

theorem pool_of_choice (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (jump : Cross c z 3 u i j A t) (parts : Parts E A Y G U W)
    (ch : One.Choice z i A U K C) : Pool c z i j A K C G := by
  obtain ⟨mi, mj, ij⟩ := s.jump bd
  obtain ⟨nk, _, dis⟩ := List.nodup_append.mp (ch.split.nodup_iff.mpr jump.nd)
  have up (a : Fin m) (ha : a ∈ K) := (parts.u a).mp (ch.sub ha)
  have sub (a : Fin m) (ha : a ∈ K ++ G) : a ∈ E := by
    rcases List.mem_append.mp ha with ak | ag
    · exact (up a ak).1
    · exact ((parts.g a).mp ag).1
  have ig : i ∉ K ++ G := fun h => mi (sub i h)
  have jg : j ∉ K ++ G := fun h => mj (sub j h)
  have nd : (K ++ G).Nodup := append_nd nk parts.ng
    (fun a ak ag => ((parts.g a).mp ag).2.1 (up a ak).2.1)
  refine ⟨by simp [ij.symm, jg, ig, nd], ch.split, ?_,
    fun a ha => Nat.le_trans (ch.bound a ha) jump.room, ?_⟩
  · intro a ac inside
    have aa := ch.split.mem_iff.mp (List.mem_append_right _ ac)
    rcases List.mem_cons.mp inside with rfl | inside
    · exact jump.mj aa
    rcases List.mem_cons.mp inside with rfl | inside
    · exact jump.mi aa
    rcases List.mem_append.mp inside with ak | ag
    · exact dis a ak a ac rfl
    · exact ((parts.g a).mp ag).2.1 aa
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | kg
    · exact Nat.le_refl _
    · exact s.dom a (sub a kg) i mi

theorem away (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (parts : Parts E A Y G U W) (ch : One.Choice z i A U K C)
    (ha : a ∈ W) : a ∉ j :: i :: (K ++ G) := by
  obtain ⟨he, _, hy⟩ := (parts.w a).mp ha
  obtain ⟨mi, mj, _⟩ := s.jump bd
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact mj he
  rcases List.mem_cons.mp h with rfl | h
  · exact mi he
  rcases List.mem_append.mp h with ak | ag
  · exact ((parts.u a).mp (ch.sub ak)).2.2 hy
  · exact ((parts.g a).mp ag).2.2 hy

/-- The endpoint to be kept after all scheduled answers can be chosen last. -/
theorem settle {P Q : Row m → Row m → Prop} (play : Plays M z P)
    (finish : ∀ x y, P x y → Q x y ∨ Q y x) : Plays M z Q := by
  induction play with
  | last final =>
    obtain ⟨x, y, pair, agree⟩ := final
    rcases finish x y pair with forward | reverse
    · exact .last ⟨x, y, forward, agree⟩
    · exact .last ⟨y, x, reverse, fun k kg kf => (agree k kg kf).symm⟩
  | step nd ne answer _ ih => exact .step nd ne answer (fun i hi => ih i hi finish)

theorem cost (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (parts : Parts E A Y G U W) (ch : One.Choice z i A U K C) (pos : G ≠ [])
    (extra : ∀ x y g f D, Ends c z R u i j A t C (i :: (K ++ G)) x y g f D →
      voteN c 3 3 u v y = true →
      (Y.length = 3 → v < (↑(Y.map (other c x)).sum : Int)) →
      Reserve c R (voteN c 3 3 u v) (j :: i :: (K ++ G)) e x y ∨
        Reserve c R (voteN c 3 3 u v) (j :: i :: (K ++ G)) e y x) :
    G.length + K.length + 1 + e ≤ d := by
  have pool := pool_of_choice s bd jump parts ch
  have inc (a) (ha : a ∈ K ++ G) : a ∈ E ∧ a ∉ Y := by
    rcases List.mem_append.mp ha with ak | ag
    · have h := (parts.u a).mp (ch.sub ak)
      exact ⟨h.1, h.2.2⟩
    · have h := (parts.g a).mp ag
      exact ⟨h.1, h.2.2⟩
  have sep (a) (ha : a ∈ Y) : a ∉ i :: (K ++ G) := by
    intro h
    rcases List.mem_cons.mp h with rfl | kg
    · exact guard.data.2.2 ha
    · exact (inc a kg).2 ha
  have plays : Plays (j :: i :: (K ++ G)) z
      (Reserve c R (voteN c 3 3 u v) (j :: i :: (K ++ G)) e) := by
    cases guard with
    | joint nd len mi mj order test =>
      have big (a) (ha : a ∈ K ++ G) := s.dom a (inc a ha).1 j (s.jump bd).2.1
      apply settle (joint_rule hz jump pool order big)
      rintro x y ⟨g, f, D, ends, cf, yf⟩
      have free (a) (ha : a ∈ Y) : a ∉ j :: i :: (K ++ G) := by
        intro h
        exact (List.mem_cons.mp h).elim (fun eq => mj (eq ▸ ha)) (sep a ha)
      have fy : f ∉ Y := fun h => free f h ends.gf.2
      have same : Y.map (other c y) = Y.map (other c z) :=
        List.map_congr_left fun a ha => congrArg (c a - ·) (ends.off a (free a ha)).2
      apply extra x y g f D ends _ (by omega)
      refine voteN_true.mpr ⟨ends.raised.passes, f :: Y, List.nodup_cons.mpr ⟨fy, nd⟩,
        by simp [len], ?_⟩
      rw [List.map_cons, List.sum_cons, same]
      have := jump.pos
      have := hz.1 j
      unfold other at test ⊢
      omega
    | marked nd len mi pass =>
      apply settle (marked_rule hz jump pool (.inl pos))
      rintro x y ⟨g, f, D, ends, _, xj, yj⟩
      have le (a) (ha : a ∈ Y) : x a ≤ z a ∧ y a ≤ z a := by
        by_cases aj : a = j
        · rw [aj]
          exact ⟨xj, yj⟩
        obtain ⟨xa, ya⟩ := ends.off a (by simp [aj, sep a ha])
        exact ⟨Nat.le_of_eq xa, Nat.le_of_eq ya⟩
      have lx := mass_sum_le (U := Y) (x := other c z) (y := other c x)
        (fun a ha => Nat.sub_le_sub_left (le a ha).1 _)
      have ly := mass_sum_le (U := Y) (x := other c z) (y := other c y)
        (fun a ha => Nat.sub_le_sub_left (le a ha).2 _)
      exact extra x y g f D ends
        (voteN_true.mpr ⟨ends.raised.passes, Y, nd, len, by omega⟩) (fun _ => by omega)
  have bound := play_lower s.ok plays
  simp only [List.length_cons, List.length_append] at bound
  omega

#print axioms cost

end Transfers.Triple.Jump
