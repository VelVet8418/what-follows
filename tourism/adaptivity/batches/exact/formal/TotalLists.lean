import TotalPattern

/-!
# Sufficient lists for the shorter family

Start by reading the six. On zero, inspect the sevens and use either
Z or O as a final list. With just two batches, a zero on the six can
be followed by the sevens and the entire tail.
-/
namespace Transfers.ExactTotal.Family
variable {m : Nat} {f : Family m} {i j : Fin m} {x y z : Row m}
  {Q : List (Fin m)}

theorem primary (ok : f.OK x) (yes : f.Yes x) (pos : 0 < x f.b) :
    ∃ j ∈ f.M, f.b ≠ j ∧ x f.b + x j = 8 := by
  obtain ⟨i,j,hi,ne,sum,_,_,main,reg⟩ := shape ok yes
  by_cases e : i = f.b
  · subst i
    exact ⟨j,main rfl,ne,sum⟩
  have tail := reg ((f.inH.mp hi).resolve_right e)
  have bj : f.b ≠ j := fun eq => f.high_tail f.hb (eq.symm ▸ tail)
  have atb := congrFun (unique_pair (x := x) ne (by rw [ok.2,sum]; omega)) f.b
  rw [off (Ne.symm e) bj] at atb
  omega

theorem regular (ok : f.OK x) (yes : f.Yes x) (zero : x f.b = 0) :
    ∃ i ∈ f.A, ∃ j ∈ f.T, i ≠ j ∧ x i + x j = 8 ∧ (x i = 6 ∨ x i = 7) := by
  obtain ⟨i,j,hi,ne,sum,large,_,_,reg⟩ := shape ok yes
  have a := (f.inH.mp hi).resolve_right (by intro h; rw [h] at large; omega)
  have tail := reg a
  have := f.small tail
  have := ok.1 j
  have := ok.1 i
  have := f.ca i a
  exact ⟨i,a,j,tail,ne,sum,by omega⟩

theorem visible_pair (ok : f.OK y) (yes : f.Yes y) (hz : f.OK z)
    (same : Agree Q y z) (ne : i ≠ j) (sum : y i + y j = 8) (hi : i ∈ Q) (hj : j ∈ Q) :
    f.Yes z := by
  rw [← same_pair ne (ok.2.trans hz.2.symm) (by rw [ok.2,sum]; omega) (same i hi) (same j hj)]
  exact yes

theorem finish_main (ok : f.OK y) (yes : f.Yes y) (hz : f.OK z)
    (pos : 0 < y f.b) (same : Agree Q y z) (seen : f.b ∈ Q) (read : f.M ⊆ Q) :
    f.Yes z := by
  obtain ⟨j,hj,ne,sum⟩ := primary ok yes pos
  exact visible_pair ok yes hz same ne sum seen (read hj)

theorem finish_regular (ok : f.OK y) (yes : f.Yes y) (hz : f.OK z)
    (zero : y f.b = 0) (same : Agree Q y z) (seen : f.b ∈ Q) (read : f.A ⊆ Q)
    (six : ∀ i ∈ f.A, y i = 6 → f.O ⊆ Q) (seven : ∀ i ∈ f.A, y i = 7 → f.Z ⊆ Q) :
    f.Yes z := by
  obtain ⟨i,hi,j,hj,ne,sum,h⟩ := regular ok yes zero
  rcases h with h | h
  · have ho : j ∈ f.O := (f.inT.mp hj).resolve_right fun hl => by
      have := f.cl _ hl
      have := ok.1 j
      omega
    exact visible_pair ok yes hz same ne sum (read hi) (six i hi h ho)
  have zi := (same i (read hi)).symm.trans h
  obtain ⟨l,il,one,eq⟩ := Game.one_left (i := i) hz (by omega)
  have low : l ∈ f.T := by
    apply (f.cover l).resolve_left
    intro cl
    have hl : l ∈ Q := by
      rcases f.inC.mp cl with hh | hz'
      · rcases f.inH.mp hh with a | e
        · exact read a
        rw [e]; exact seen
      exact seven _ hi h hz'
    have yj := congrFun (unique_pair (x := y) ne (by rw [ok.2,sum]; omega)) l
    rw [off il.symm (fun e => f.ct cl (e.symm ▸ hj))] at yj
    have := same l hl
    omega
  rw [eq,zi]
  exact (f.good_pair (f.ha hi) low (by decide) (by rw [f.ca _ hi]; decide) (f.caps l).1).2

theorem fixed (f : Family m) : Sufficient f.c 8 f.vote f.active := by
  have cert (y z) (ok : f.OK y) (yes : f.Yes y) (hz : f.OK z)
      (same : Agree f.active y z) : f.Yes z := by
    have sub : f.C ⊆ f.active := fun _ h => List.mem_append.mpr (.inl h)
    have seen := sub (f.hc f.hb)
    have oz : f.M ⊆ f.active := by
      intro j hj
      rcases f.inM.mp hj with a | a
      · exact sub (f.zc a)
      exact List.mem_append.mpr (.inr a)
    by_cases zero : y f.b = 0
    · exact finish_regular ok yes hz zero same seen (fun _ h => sub (f.hc (f.ha h)))
        (fun _ _ _ _ ho => oz (f.inM.mpr (.inr ho))) (fun _ _ _ _ h => sub (f.zc h))
    exact finish_main ok yes hz (by omega) same seen oz
  intro y z hy hz same
  exact Bool.eq_iff_iff.mpr ⟨fun h => cert y z hy h hz same,
    fun h => cert z y hz h hy (fun i hi => (same i hi).symm)⟩

/-- With just one three and one unit, ask all twos first. A nonzero
reply calls for the high positions. On all zeros read the six and
the three. If these are zero too, the seven and the unit must be full. -/
theorem endpoint (one : f.Z.length = 1 ∧ f.L.length = 1) :
    TwoBatchAtMost f.c 8 f.vote f.depth := by
  have a : f.A.length = 1 := by have := f.someA; have := f.lengthZ; omega
  apply two_batch_iff.mpr
  refine ⟨f.O,?_⟩
  intro x _
  by_cases nonzero : ∃ o ∈ f.O, 0 < x o
  · obtain ⟨o,ho,pos⟩ := nonzero
    refine ⟨f.H,by simp [H,depth,a,one.1],?_⟩
    intro y z hy hz ay az same
    have agree := Game.agree_all ay az same
    have cert (u v) (hu : f.OK u) (hv : f.OK v) (au : Agree f.O u x)
        (eq : Agree (f.O ++ f.H) u v) (yes : f.Yes u) : f.Yes v := by
      obtain ⟨i,j,hi,ne,sum,_⟩ := shape hu yes
      have os : o = j := by
        apply Decidable.byContradiction
        intro miss
        have oi : o ≠ i := fun e => f.high_tail hi (e ▸ f.ot ho)
        have val := congrFun (unique_pair (x := u) ne (by rw [hu.2,sum]; omega)) o
        rw [off oi miss,au o ho] at val
        omega
      exact visible_pair hu yes hv eq ne sum (List.mem_append.mpr (.inr hi))
        (List.mem_append.mpr (.inl (os ▸ ho)))
    exact Bool.eq_iff_iff.mpr ⟨cert y z hy hz ay agree,
      cert z y hz hy az (fun i hi => (agree i hi).symm)⟩
  refine ⟨f.b :: f.Z,by simp [depth,one.1],?_⟩
  intro y z hy hz ay az same
  have agree := Game.agree_all ay az same
  let S := f.O ++ (f.b :: f.Z)
  have seen : f.b ∈ S := by simp [S]
  have read : f.M ⊆ S := by
    intro i hi
    rcases f.inM.mp hi with h | h <;> simp [S,h]
  have cert (u v) (hu : f.OK u) (hv : f.OK v) (au : Agree f.O u x)
      (eq : Agree S u v) (yes : f.Yes u) : f.Yes v := by
    by_cases pos : 0 < u f.b
    · exact finish_main hu yes hv pos eq seen read
    obtain ⟨i,hi,j,hj,ne,sum,_⟩ := regular hu yes (by omega)
    have upper := hu.1 i
    rw [f.ca _ hi] at upper
    have unit : j ∈ f.L := (f.inT.mp hj).resolve_left fun ho =>
      nonzero ⟨j,ho,by rw [← au j ho]; omega⟩
    have li : f.A = [i] := by
      obtain ⟨p,h⟩ := List.length_eq_one_iff.mp a
      rw [h] at hi ⊢
      rw [List.mem_singleton.mp hi]
    have lj : f.L = [j] := by
      obtain ⟨p,h⟩ := List.length_eq_one_iff.mp one.2
      rw [h] at unit ⊢
      rw [List.mem_singleton.mp unit]
    have zero (l) (miss : l ∉ [i,j]) : v l = 0 := by
      have ls : l ∈ S := by
        have all := f.cover l
        simp only [C,H,T,li,lj,List.mem_append,List.mem_singleton] at all
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
        simp only [S,List.mem_append,List.mem_cons]
        exact all.elim (fun h => h.elim (fun e => .inr (.inl (e.resolve_left miss.1)))
          (fun hz => .inr (.inr hz))) (fun h => .inl (h.resolve_right miss.2))
      rw [← eq l ls]
      exact Gap.outside_zero (U := [i,j]) (by simp [ne]) (by simp [hu.2,sum]) miss
    have rest := Batch.total_supported (E := [i,j]) (by simp [ne]) zero
    simp only [hv.2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at rest
    have bu := hu.1 j
    have bv := hv.1 j
    have av := hv.1 i
    rw [f.cl _ unit] at bu bv
    rw [f.ca _ hi] at av
    rw [← same_pair (x := u) (y := v) ne (hu.2.trans hv.2.symm)
      (by rw [hu.2,sum]; omega) (by omega) (by omega)]
    exact yes
  exact Bool.eq_iff_iff.mpr ⟨cert y z hy hz ay agree,
    cert z y hz hy az (fun i hi => (agree i hi).symm)⟩

theorem batch_upper (f : Family m) : TwoBatchAtMost f.c 8 f.vote f.price := by
  unfold price
  split
  · next one => exact endpoint one
  by_cases le : f.cost ≤ max f.depth f.shortCost
  · rw [Nat.min_eq_left le,← f.lenA]
    exact two_batch_of_sufficient f.fixed
  rw [Nat.min_eq_right (by omega)]
  apply two_batch_iff.mpr
  refine ⟨[f.b],?_⟩
  intro x _
  by_cases zero : x f.b = 0
  · refine ⟨f.A ++ f.T,?_,?_⟩
    · simp only [List.length_cons,List.length_nil,List.length_append,T,shortCost]
      omega
    intro y z hy hz ay az same
    have cert (u v) (hu : f.OK u) (hv : f.OK v) (au : Agree [f.b] u x)
        (eq : Agree (f.A ++ f.T) u v) (yes : f.Yes u) : f.Yes v := by
      obtain ⟨i,hi,j,hj,ne,sum,_⟩ := regular hu yes ((au _ (by simp)).trans zero)
      exact visible_pair hu yes hv eq ne sum (List.mem_append.mpr (.inl hi))
        (List.mem_append.mpr (.inr hj))
    exact Bool.eq_iff_iff.mpr ⟨cert y z hy hz ay same,cert z y hz hy az
      (fun i hi => (same i hi).symm)⟩
  refine ⟨f.M,?_,?_⟩
  · simp only [List.length_cons,List.length_nil,M,List.length_append,depth]
    omega
  intro y z hy hz ay az same
  have all := Game.agree_all ay az same
  have py := ay f.b (by simp)
  have pz := az f.b (by simp)
  have sub : f.M ⊆ [f.b] ++ f.M := fun _ h => List.mem_append.mpr (.inr h)
  exact Bool.eq_iff_iff.mpr ⟨fun h => finish_main hy h hz (by omega) all (by simp) sub,
    fun h => finish_main hz h hy (by omega) (fun i hi => (all i hi).symm) (by simp) sub⟩

private def ask : List (Fin m) → Tree m
  | [] => .leaf true
  | i :: rest => .ask i fun _ => ask rest

private theorem path (Q : List (Fin m)) (x : Row m) : (ask Q).path x = Q := by
  induction Q with
  | nil => rfl
  | cons i rest ih => rw [ask,Tree.path,ih]

theorem tree_upper (f : Family m) : AdaptiveAtMost f.c 8 f.vote f.depth := by
  let scan := Tree.ask f.b (fun r => if r = 0 then ask f.A else .leaf true)
  apply OrderedGap.complete_scan scan
  intro x hx yes
  unfold scan
  rw [Tree.path]
  by_cases zero : x f.b = 0
  · rw [ite_eq_left zero,path]
    obtain ⟨i,hi,j,hj,ij,sum,cases⟩ := regular hx yes zero
    have test (y z) (hy : f.OK y) (hz : f.OK z) (ok : f.Yes y)
        (matchx : Agree (f.b :: f.A) x y) (last : List (Fin m))
        (same : Agree ((f.b :: f.A) ++ last) y z)
        (six : x i = 6 → last = f.O) (seven : x i = 7 → last = f.Z) : f.Yes z := by
      have seen : f.b ∈ (f.b :: f.A) ++ last := by simp
      have read : f.A ⊆ (f.b :: f.A) ++ last :=
        fun _ h => List.mem_append.mpr (.inl (List.mem_cons_of_mem _ h))
      have only (p) (hp : p ∈ f.A) (large : 6 ≤ y p) : p = i := by
        have e := matchx p (List.mem_cons_of_mem f.b hp)
        by_cases eq : p = i
        · exact eq
        have := pair_le x eq
        have := hx.2
        omega
      have equal := matchx i (List.mem_cons_of_mem f.b hi)
      apply finish_regular hy ok hz ((matchx _ List.mem_cons_self).symm.trans zero) same seen read
      · intro p hp val l hl
        have eq := only p hp (by omega)
        subst p
        exact List.mem_append.mpr (.inr (by rw [six (by omega)]; exact hl))
      intro p hp val l hl
      have eq := only p hp (by omega)
      subst p
      exact List.mem_append.mpr (.inr (by rw [seven (by omega)]; exact hl))
    have := f.lengthO
    have := f.lengthZ
    rcases cases with xi | xi
    · exact ⟨f.O,by rw [List.length_cons]; unfold depth; omega,fun y z hy hz ok matchx same =>
        test y z hy hz ok matchx _ same (fun _ => rfl) (fun _ => by omega)⟩
    exact ⟨f.Z,by rw [List.length_cons]; unfold depth; omega,fun y z hy hz ok matchx same =>
      test y z hy hz ok matchx _ same (fun _ => by omega) (fun _ => rfl)⟩
  rw [ite_eq_right zero,Tree.path]
  refine ⟨f.M,?_,?_⟩
  · simp only [List.length_cons,List.length_nil,M,List.length_append,depth]; omega
  intro y z hy hz ok ay same
  have := ay f.b (by simp)
  exact finish_main hy ok hz (by omega) same (by simp) (fun _ h => List.mem_append.mpr (.inr h))

#print axioms fixed
#print axioms endpoint
#print axioms batch_upper
#print axioms tree_upper

end Transfers.ExactTotal.Family
