import SingleEmpty
import SingleProduct
import Strategies

/-!
# How the replies force enough questions

When G is nonempty, j may be queried at any time. If the last reserved
answer is zero, pay for a unit at another place by subtracting it from
the reply at j. Otherwise keep the original reply at j.
-/

namespace Transfers.One

variable {m : Nat} {c z w : Row m} {R h k d s : Nat} {u v : Int}
variable {E A Y Z G U W K C : List (Fin m)} {i j : Fin m}

/-- A single play works for both applications. Its endpoint relation P
    is supplied by either the product argument or a reserve of extra queries. -/
theorem play_candidates {P : Row m → Row m → Prop}
    (st : Stage c z R h k d u v E i j A s) (tr : Transfer j i z w)
    (prior : Prior c z w k v E A i j Y Z) (parts : Parts E A Y G U W)
    (ch : Choice z i A U K C) (pos : 0 < G.length)
    (settle : ∀ x y X, Endpoints c z R h k s u v W X x y →
      (∀ a ∈ C, a ∈ X ∧ y a = z a) → P x y) :
    Plays (j :: i :: (K ++ G)) z P := by
  have pool := prepare st prior parts ch
  have no : i ∉ Y := by
    intro iy
    obtain ⟨a, ag⟩ := List.exists_mem_of_ne_nil G (by intro e; simp [e] at pos)
    obtain ⟨ae, aa, ay⟩ := (parts.g a).mp ag
    exact (List.mem_append.mp (prior.forced iy ae)).elim aa ay
  obtain ⟨L, last, order, cap, lastLow⟩ := split_small st parts pos
  let reply := if last = 0 then z j - 1 else z j
  let donor := if last = 0 then 1 else last
  have low := st.jump.small j st.frame.ij.symm st.jump.mj
  have pay := st.jump.pos
  apply play_marked (L := K.map z ++ L) (a := last) (reply := reply) pool.nd pool.miss
  · have eq := order.length_eq
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at eq ⊢
    omega
  · -- The old donor remains unasked.
    intro g T perm r vals off
    have places := (List.Perm.swap j g T).trans (perm.cons j)
    rw [List.append_assoc] at vals
    have sm (n) (hn : n ∈ L ++ [last]) : n ≤ s := by
      rcases List.mem_append.mp hn with x | x
      · exact cap n x
      · exact (List.mem_singleton.mp x).symm ▸ lastLow
    have away (a) (ha : a ∉ j :: i :: (K ++ G)) : r a = z a :=
      off a (fun h => ha (List.mem_cons_of_mem _ h))
    have sum : ((j :: i :: (K ++ G)).map z).sum = z i + z j + (T.map r).sum := by
      rw [vals.sum_nat, List.sum_append, order.sum_nat]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      omega
    obtain ⟨x, y, X, ends, _, _, _, fixed, rest⟩ := complete st tr prior parts pool
      places vals sm away (by simp) (perm.mem_iff.mp List.mem_cons_self) (fun _ => rfl)
      (fun _ => Nat.le_refl _) pay low sum
    exact ⟨x, y, settle x y X ends fixed, rest⟩
  · -- The reply at j has been recorded. Two other places are free.
    intro g f T perm r vals rj off
    have places : (g :: f :: j :: T).Perm (j :: i :: (K ++ G)) :=
      ((List.Perm.swap j f T).cons g).trans
        ((List.Perm.swap j g (f :: T)).trans (perm.cons j))
    have values : ((j :: T).map r).Perm (K.map z ++ (reply :: L)) := by
      rw [List.map_cons, rj]
      exact (vals.cons _).trans List.perm_middle.symm
    have facts : r j ≤ z j ∧ 0 < donor ∧ donor ≤ s ∧ reply ≤ s ∧
        donor + reply = z j + last := by
      rw [rj]
      by_cases zero : last = 0 <;> simp [donor, reply, zero] <;> omega
    obtain ⟨rle, db, ds, rs, bal⟩ := facts
    have sm (n) (hn : n ∈ reply :: L) : n ≤ s :=
      (List.mem_cons.mp hn).elim (fun e => e.symm ▸ rs) (cap n)
    have hf := perm.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)
    have fj : f = j → donor ≤ z j := fun e => False.elim (pool.miss (e ▸ hf))
    have sum : ((j :: i :: (K ++ G)).map z).sum = z i + donor + ((j :: T).map r).sum := by
      rw [values.sum_nat]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have total := order.sum_nat
      rw [List.sum_append, List.sum_cons, List.sum_nil] at total
      omega
    obtain ⟨x, y, X, ends, _, _, _, fixed, rest⟩ := complete st tr prior parts pool
      places values sm off (fun _ => rle) (perm.mem_iff.mp List.mem_cons_self)
      (fun e => False.elim (no e)) fj db ds sum
    exact ⟨x, y, settle x y X ends fixed, rest⟩

/-- If the total on W exceeds the separating level, independent questions
    are needed on W and on j, i and G. -/
theorem high_case (st : Stage c z R h k d u v E i j A s)
    (tr : Transfer j i z w) (prior : Prior c z w k v E A i j Y Z)
    (parts : Parts E A Y G U W) (many : s + 1 ≤ (W.map z).sum) : False := by
  have ch : Choice z i A U [] A := ⟨by simp, by simp, by simp⟩
  have left : Plays (j :: i :: G) z (fun x y => ∃ X, Endpoints c z R h k s u v W X x y) := by
    by_cases pos : 0 < G.length
    · exact play_candidates st tr prior parts ch pos (fun _ _ X ends _ => ⟨X, ends⟩)
    have nil : G = [] := List.length_eq_zero_iff.mp (by omega)
    subst G
    obtain ⟨x, y, X, ends, _, _, _, _, rest⟩ :=
      assigned (g := i) (L := []) (r := z) st tr prior parts ch
        (List.Perm.refl _) rfl (fun _ _ => rfl)
    exact .last ⟨x, y, ⟨X, ends⟩, fun a aj ai => rest a ai aj⟩
  have sep (t) (ht : t ∈ j :: i :: G) (tw : t ∈ W) : False := by
    obtain ⟨te, _, ty⟩ := (parts.w t).mp tw
    rcases List.mem_cons.mp ht with rfl | ht
    · exact st.frame.mj te
    rcases List.mem_cons.mp ht with rfl | hg
    · exact st.frame.mi te
    · exact ((parts.g t).mp hg).2.2 ty
  have room (t) (tw : t ∈ W) : s + 1 ≤ c t :=
    Nat.le_trans (Nat.succ_le_succ st.jump.low)
      (Nat.le_trans st.jump.room (st.frame.dom t ((parts.w t).mp tw).1).1)
  have small (t) (tw : t ∈ W) : z t ≤ s := by
    obtain ⟨te, ta, _⟩ := (parts.w t).mp tw
    exact st.jump.small t (fun eq => st.frame.mi (eq ▸ te)) ta
  have bound := product_bound st.ok left sep parts.nw room small many
  have := (parts.one st.frame st.jump.len prior.len).2
  simp only [List.length_cons] at bound
  omega

/-- If little mass lies on W, a passing endpoint still admits a hidden
    transfer from a large fixed companion whenever the count is short. -/
theorem low_case (st : Stage c z R h k d u v E i j A s)
    (tr : Transfer j i z w) (prior : Prior c z w k v E A i j Y Z)
    (parts : Parts E A Y G U W) (mass : (W.map z).sum ≤ s) (pos : 0 < G.length) :
    False := by
  obtain ⟨sizeU, sizeW⟩ := parts.one st.frame st.jump.len prior.len
  obtain ⟨K, C, ch, large⟩ := choose_mobile st parts
  have pool := prepare st prior parts ch
  let V := j :: i :: (K ++ G)
  let n := d - (K.length + G.length)
  have play : Plays V z (Reserve c R (voteN c h k u v) V n) := by
    apply play_candidates st tr prior parts ch pos
    intro x y X ends fixed
    refine ⟨ends.hx, ends.hy, ends.flip, ?_⟩
    intro Q short
    unfold n at short
    obtain ⟨a, ac, aq, high⟩ := large Q (by omega)
    have positive := Nat.lt_of_lt_of_le st.jump.pos (st.jump.small j st.frame.ij.symm st.jump.mj)
    obtain ⟨b, bw, bq, low⟩ := find_slack parts.nw positive mass Q (by omega)
    obtain ⟨be, _, by'⟩ := (parts.w b).mp bw
    obtain ⟨ax, ya⟩ := fixed a ac
    have av : a ∉ V := pool.clear st.jump a ac
    have bv : b ∉ V := by
      intro e
      rcases List.mem_cons.mp e with eq | hb
      · exact st.frame.mj (eq ▸ be)
      · exact pool.avoid b by' (fun eq => st.frame.mi (eq ▸ be)) hb
    have room := Nat.le_trans st.jump.room (st.frame.dom b be).1
    have := st.jump.low
    have yb := (ends.fixed b bw).2
    obtain ⟨r, hr, fail, same⟩ := restore (Q := V ++ Q) ends.hy ends.raised ax
      (by omega) (ends.sep b bw) (by omega) (by omega) (by simp [av, aq]) (by simp [bv, bq])
    exact ⟨r, hr, fun eq => fail (voteN_true.mp (eq.trans ends.passing)).1,
      fun t ht => same t (List.mem_append.mpr (.inl ht)),
      fun t ht => same t (List.mem_append.mpr (.inr ht))⟩
  have bound := play_lower st.ok play
  simp only [V, n, List.length_cons, List.length_append] at bound
  omega

#print axioms play_candidates
#print axioms high_case
#print axioms low_case

end Transfers.One
