import DisjointSupport

/-!
# Certifying a full support

With two unobserved positives and an unobserved nonunit position,
a passing transcript can force success only when all hidden entries
are positive. Also record the converse test used by a fixed follow-up.
-/
namespace Transfers.DisjointSupport

variable {m R h k : Nat} {c x y : Row m} {v : Int}
variable {E Q : List (Fin m)} {i j l a : Fin m}

def Forces (c : Row m) (R h k : Nat) (v : Int) (x : Row m) (Q : List (Fin m)) : Prop :=
  ∀ y, Feasible c R y → Agree Q x y → voteN c h k (↑R - 1) v y = true

theorem Forces.pass (cert : Forces c R h k v x Q) (hx : Feasible c R x) :
    voteN c h k (↑R - 1) v x = true :=
  cert x hx (fun _ _ => rfl)

theorem Forces.same (cert : Forces c R h k v x Q) (agree : Agree Q x y) :
    Forces c R h k v y Q :=
  fun z hz matchY => cert z hz (fun b hb => (agree b hb).trans (matchY b hb))

/-- A transfer into a hidden zero may not create another positive. -/
theorem Forces.split (cert : Forces c R h k v x Q) (sep : Separated c R h k v)
    (hx : Feasible c R x) (big : 2 ≤ x i) (zero : x j = 0) (room : 0 < c j)
    (hi : i ∉ Q) (hj : j ∉ Q) : False := by
  have ij : i ≠ j := by intro eq; rw [eq] at big; omega
  obtain ⟨z,hz,tr⟩ := Batch.move_unit hx ij (by omega) (by omega)
  obtain ⟨U,u,mu⟩ := (support_iff sep hx).mp (cert.pass hx)
  obtain ⟨V,t,mv⟩ := (support_iff sep hz).mp (cert z hz (Batch.transfer_agree tr hi hj))
  have hole : j ∉ U := fun h => (Nat.ne_of_gt ((mu j).mp h)) zero
  have sub : j :: U ⊆ V := by
    intro b hb
    apply (mv b).mpr
    rcases List.mem_cons.mp hb with rfl | e
    · rw [tr.gain]; omega
    by_cases bi : b = i
    · rw [bi]; have := tr.loss; omega
    have bj : b ≠ j := fun eq => hole (eq ▸ e)
    rw [← tr.off b bi bj]
    exact (mu b).mp e
  have := (List.nodup_cons.mpr ⟨hole,u.nd⟩).length_le_of_subset sub
  rw [List.length_cons,u.len,t.len] at this
  omega

/-- A hidden unit cannot be merged into a second hidden positive. -/
theorem Forces.merge (cert : Forces c R h k v x Q) (sep : Separated c R h k v)
    (hx : Feasible c R x) (ij : i ≠ j) (one : x i = 1) (pos : 0 < x j)
    (room : x j < c j) (hi : i ∉ Q) (hj : j ∉ Q) : False := by
  obtain ⟨z,hz,tr⟩ := Batch.move_unit hx ij (by omega) room
  obtain ⟨U,u,mu⟩ := (support_iff sep hx).mp (cert.pass hx)
  obtain ⟨V,t,mv⟩ := (support_iff sep hz).mp (cert z hz (Batch.transfer_agree tr hi hj))
  have loss := tr.loss
  have hole : i ∉ V := fun mem => by have := (mv i).mp mem; omega
  have sub : i :: V ⊆ U := by
    intro b hb
    apply (mu b).mpr
    rcases List.mem_cons.mp hb with rfl | e
    · omega
    by_cases bj : b = j
    · exact bj.symm ▸ pos
    have bi : b ≠ i := fun eq => hole (eq ▸ e)
    rw [tr.off b bi bj]
    exact (mv b).mp e
  have := (List.nodup_cons.mpr ⟨hole,t.nd⟩).length_le_of_subset sub
  rw [List.length_cons,u.len,t.len] at this
  omega

theorem Forces.mixed (cert : Forces c R h k v x Q) (sep : Separated c R h k v)
    (hx : Feasible c R x) (pos : ∀ b, 0 < c b)
    (il : i ≠ l) (pi : 0 < x i) (pl : 0 < x l) (zero : x j = 0) (large : 2 ≤ c a)
    (hi : i ∉ Q) (hl : l ∉ Q) (hj : j ∉ Q) (ha : a ∉ Q) : False := by
  have tiny (b) (hb : b ∉ Q) : x b ≤ 1 :=
    Nat.le_of_not_gt fun big => cert.split sep hx big zero (pos j) hb hj
  have xi : x i = 1 := by have := tiny i hi; omega
  have xl : x l = 1 := by have := tiny l hl; omega
  have xa := tiny a ha
  by_cases pa : 0 < x a
  · by_cases ia : i = a
    · exact cert.merge sep hx (by rw [← ia]; exact il.symm) xl pa (by omega) hl ha
    exact cert.merge sep hx ia xi pa (by omega) hi ha
  have ia : i ≠ a := fun e => pa (e ▸ pi)
  have la : l ≠ a := fun e => pa (e ▸ pl)
  obtain ⟨z,hz,tr⟩ := Batch.move_unit hx ia pi (by omega)
  have cert' := cert.same (Batch.transfer_agree tr hi ha)
  have zl := tr.off l il.symm la
  have za := tr.gain
  exact cert'.merge sep hz la (by omega) (by omega) (by omega) hl ha

/-- A fixed certificate may hide only positives, or only zeros. -/
theorem uniform (ok : Admissible c R h k v E) (hx : Feasible c R x)
    (off : ∀ b, b ∉ E → x b = 0)
    (hidden : (∀ b, b ∉ Q → b ∈ E) ∨ (∀ b, b ∉ Q → b ∉ E)) :
    Forces c R h k v x Q := by
  intro y hy agree
  apply ok.yes hy
  intro b hb
  rcases hidden with yes | no
  · have seen : b ∈ Q := Decidable.byContradiction (fun miss => hb (yes b miss))
    rw [← agree b seen,off b hb]
  have sub : E ⊆ Q := fun i hi => Decidable.byContradiction (fun miss => no i miss hi)
  have totalY := hy.2
  have totalX := hx.2
  rw [Batch.total_supported ok.nd off] at totalX
  have eq := List.map_congr_left (l := E) (f := x) (g := y) (fun i hi => agree i (sub hi))
  exact Gap.outside_zero ok.nd (by rw [← eq]; omega) hb

#print axioms Forces.split
#print axioms Forces.merge
#print axioms Forces.mixed
#print axioms uniform

end Transfers.DisjointSupport
