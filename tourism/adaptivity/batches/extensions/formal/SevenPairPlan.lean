import SevenPairRows
namespace Transfers.SevenTight
open ThirdPosition
variable {R w D B : Nat} {c x y z : Row 7} {V : Int}

theorem split_count (L : List (Fin 7)) (f : Fin 7 → Bool) :
    (L.filter f).length + (L.filter fun i => !(f i)).length = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases e : f i <;> simp [e] <;> omega

def recognize (c : Row 7) (R : Nat) (V : Int) (z : Row 7) (Q : List (Fin 7)) : Prop :=
  ∀ x y, Feasible c R x → Feasible c R y → Agree [0,1] x z → Agree [0,1] y z →
    Agree Q x y → label c R V x = true → label c R V y = true

theorem paired (o : Ordered c) (tree : AdaptiveAtMost c R (label c R V) 4)
    (eq : z 0+z 1+w=R) (pos : 0 < w) (a : 2 ≤ z 0) (b : 2 ≤ z 1) :
    ∃ Q, Q.length ≤ 3 ∧ recognize c R V z Q := by
  classical
  let X := triple (0 : Fin 7) 1 (z 0) (z 1) w
  let f := fun k => decide (Feasible c R (X k) ∧ label c R V (X k) = true)
  let E := rest.filter f
  have spec (k) : k ∈ E ↔ k ∈ rest ∧ Feasible c R (X k) ∧ label c R V (X k) = true := by
    simp [E,f]
  have hit (x) (hx : Feasible c R x) (ax : Agree [0,1] x z)
      (yes : label c R V x = true) (k) (hk : k ∈ rest) (live : 0 < x k) :
      k ∈ E ∧ w ≤ x k := by
    have := ax 0 (by decide)
    have := ax 1 (by decide)
    have mass := pass_mass hx yes (w:=w) (by omega) (by omega) (by omega) hk live
    have same : x = X k := concentrated hx ax eq hk mass
    exact ⟨(spec k).mpr ⟨hk,same ▸ hx,same ▸ yes⟩,mass⟩
  by_cases small : E.length ≤ 3
  · refine ⟨E,small,?_⟩
    intro x y hx hy ax ay read yes
    have := ax 0 (by decide)
    have := ax 1 (by decide)
    obtain ⟨k,hk,live⟩ := residual hx (by omega : x 0+x 1+w=R) pos
    obtain ⟨mem,mass⟩ := hit x hx ax yes k hk live
    have sx := concentrated hx ax eq hk mass
    have sy := concentrated hy ay eq hk (by rw [← read k mem]; exact mass)
    rw [sy,← sx]
    exact yes
  have unit : w = 1 := by
    apply Decidable.byContradiction
    intro ne
    have nd : ((0 : Fin 7) :: 1 :: E).Nodup := by
      have n : E.Nodup := (by decide : rest.Nodup).filter _
      have h0 : (0 : Fin 7) ∉ E := fun h => (by decide : (0 : Fin 7) ∉ rest) ((spec _).mp h).1
      have h1 : (1 : Fin 7) ∉ E := fun h => (by decide : (1 : Fin 7) ∉ rest) ((spec _).mp h).1
      simp [n,h0,h1]
    have test : Test c R 3 (V-1) 0 1 (z 0) (z 1) w E :=
      ⟨o.pos,nd,a,b,by omega,fun k hk => ((spec k).mp hk).2⟩
    have bad := test.lower (by omega) (by decide : 4+3 ≤ 7) tree
    simp only [List.length_cons] at bad
    omega
  let Q := rest.filter fun i => !(f i)
  have len : E.length+Q.length=5 := split_count rest f
  refine ⟨Q,by omega,?_⟩
  intro x y hx hy ax ay read yes
  have := ay 0 (by decide)
  have := ay 1 (by decide)
  obtain ⟨k,hk,live⟩ := residual hy (by omega : y 0+y 1+w=R) pos
  have mem : k ∈ E := by
    by_cases h : f k = true
    · exact List.mem_filter.mpr ⟨hk,h⟩
    have hq : k ∈ Q := List.mem_filter.mpr ⟨hk,by simp [h]⟩
    exact (hit x hx ax yes k hk (by rw [read k hq]; exact live)).1
  have sy : y = X k := concentrated hy ay eq hk (by omega)
  rw [sy]
  exact ((spec k).mp mem).2.2

theorem Ordered.single_plan (o : Ordered c) (far : c 0+c 2+c 5 < R)
    (tree : AdaptiveAtMost c R (label c R V) 4) : TwoBatchAtMost c R (label c R V) 5 := by
  apply two_batch_iff.mpr
  refine ⟨[0,1],?_⟩
  intro z _
  suffices ∃ Q, Q.length ≤ 3 ∧ recognize c R V z Q by
    obtain ⟨Q,len,ok⟩ := this
    refine ⟨Q,by simp; omega,?_⟩
    intro x y hx hy ax ay read
    exact Bool.eq_iff_iff.mpr ⟨ok x y hx hy ax ay read,
      ok y x hy hx ay ax (fun i hi => (read i hi).symm)⟩
  by_cases tail : ∃ x t, Feasible c R x ∧ Agree [0,1] x z ∧
      label c R V x = true ∧ t ∉ core ∧ 0 < x t
  · obtain ⟨x,t,hx,ax,yes,miss,live⟩ := tail
    obtain ⟨a,b⟩ := o.ends far hx yes miss live
    have := ax 0 (by decide)
    have := ax 1 (by decide)
    have rest' := (by decide : ∀ t : Fin 7, t ∉ core → t = 5 ∨ t = 6) t miss
    have := hx.2
    have := total7 x
    have big : z 0+z 1 < R := by rcases rest' with rfl|rfl <;> omega
    exact paired o tree (w:=R-(z 0+z 1)) (by omega) (by omega) (by omega) (by omega)
  refine ⟨[2,3,4],by decide,?_⟩
  intro x y hx hy ax ay read yes
  have off (t) (miss : t ∉ core) : x t = 0 :=
    Nat.eq_zero_of_not_pos fun h => tail ⟨x,t,hx,ax,yes,miss,h⟩
  have nd : core.Nodup := by decide
  have same : Agree core x y := by
    intro k hk
    rcases (by decide : ∀ k : Fin 7, k ∈ core → k ∈ [0,1] ∨ k ∈ [2,3,4]) k hk with h|h
    · exact (ax _ h).trans (ay _ h).symm
    exact read _ h
  have h := hx.2
  rw [Batch.total_supported nd off,List.map_congr_left same] at h
  have eq : x = y := by
    funext i
    by_cases hi : i ∈ core
    · exact same _ hi
    rw [off i hi,Gap.outside_zero (x:=y) nd (by rw [hy.2,h]; exact Nat.le_refl _) hi]
  rw [← eq]
  exact yes

theorem single_gap (o : Ordered c) (far : c 0+c 2+c 5 < R)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 := by
  apply batch.2
  apply Classical.byContradiction
  intro loss
  obtain rfl := only_four o tree.1 loss
  exact loss (o.single_plan far tree.1)

#print axioms single_gap
end Transfers.SevenTight
