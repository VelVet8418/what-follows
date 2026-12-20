import TriJumpPool

/-!
# Two list rules for a crossing triple

The marked rule uses a separate answer at the old donor. The joint rule
lets the donor move to whichever of the two remaining places has room.
-/

namespace Transfers.Triple.Jump

variable {m R t b d : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U : List (Fin m)} {P : List Nat} {i j g f p : Fin m}

private theorem fits (pool : Pool c z i j A K C G) (jump : Cross c z 3 u i j A t)
    (vals : (L.map r).Perm (K.map z ++ P)) (sm : ∀ n ∈ P, n ≤ t)
    (room : ∀ a ∈ L, c i ≤ c a) : ∀ a ∈ L, r a ≤ c a := by
  intro a ha
  apply Nat.le_trans _ (room a ha)
  rcases List.mem_append.mp (vals.mem_iff.mp (List.mem_map_of_mem (f := r) ha)) with ak | ap
  · obtain ⟨k, hk, eq⟩ := List.mem_map.mp ak
    rw [← eq]
    exact pool.bound _ hk
  · have := sm _ ap
    have := jump.low
    have := jump.room
    omega

/-- Move K first. On G retain a positive last entry if possible. With
no ordinary place the rule still applies if no companion has to move. -/
theorem marked_rule (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (pool : Pool c z i j A K C G) (size : G ≠ [] ∨ K = []) :
    Plays (j :: i :: (K ++ G)) z (fun x y =>
      ∃ g f D, Ends c z R u i j A t C (i :: (K ++ G)) x y g f D ∧
        g ∈ i :: (K ++ G) ∧ x j ≤ z j ∧ y j ≤ z j) := by
  obtain ⟨miss, nd⟩ := List.nodup_cons.mp pool.nd
  have pay := jump.pos
  have low := jump.small j (fun eq => miss (by simp [eq])) jump.mj
  by_cases empty : G = []
  · have nil := size.resolve_left (fun ne => ne empty)
    subst G K
    obtain ⟨x, y, D, ends, xj, yj, rest⟩ := complete (P := []) (r := z) hz jump pool
      (List.Perm.swap j i []) (List.Perm.refl []) (by simp) (fun _ _ => rfl) (by simp)
      (Nat.le_refl _) pay low (hz.1 j) (by simp [Nat.add_comm])
    exact .last ⟨x, y, ⟨i, j, D, ends, List.mem_cons_self, by omega, by omega⟩,
      fun a aj ai => rest a ai aj⟩
  obtain ⟨L, last, order, _⟩ := split_last (G.map z) (by
    rw [List.length_map]
    exact List.length_pos_iff.mpr empty)
  have small (n) (hn : n ∈ L ++ [last]) : n ≤ t := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (order.mem_iff.mp hn)
    exact pool.small jump a ha
  have lastLow := small last (by simp)
  let reply := if last = 0 then z j - 1 else z j
  let donor := if last = 0 then 1 else last
  apply play_marked (L := K.map z ++ L) (a := last) (reply := reply) nd miss
  · have eq := order.length_eq
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at eq ⊢
    omega
  · intro g T perm r vals off
    have places := (List.Perm.swap j g T).trans (perm.cons j)
    rw [List.append_assoc] at vals
    have away (a) (ha : a ∉ j :: i :: (K ++ G)) : r a = z a :=
      off a (fun h => ha (List.mem_cons_of_mem _ h))
    have sum : ((j :: i :: (K ++ G)).map z).sum = z i + z j + (T.map r).sum := by
      rw [vals.sum_nat, List.sum_append, order.sum_nat]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      omega
    have fit := fits pool jump vals small (fun a ha =>
      pool.room a (perm.mem_iff.mp (List.mem_cons_of_mem _ ha)))
    have mg := perm.mem_iff.mp List.mem_cons_self
    obtain ⟨x, y, D, ends, xj, yj, rest⟩ := complete hz jump pool places vals small away fit
      (pool.room _ mg) pay low (hz.1 j) sum
    exact ⟨x, y, ⟨g, j, D, ends, mg, by omega, by omega⟩, rest⟩
  · intro g f T perm r vals rj off
    have places : (g :: f :: j :: T).Perm (j :: i :: (K ++ G)) :=
      ((List.Perm.swap j f T).cons g).trans
        ((List.Perm.swap j g (f :: T)).trans (perm.cons j))
    have values : ((j :: T).map r).Perm (K.map z ++ (reply :: L)) := by
      rw [List.map_cons, rj]
      exact (vals.cons _).trans List.perm_middle.symm
    have facts : r j ≤ z j ∧ 0 < donor ∧ donor ≤ t ∧ reply ≤ t ∧
        donor + reply = z j + last := by
      rw [rj]
      by_cases zero : last = 0 <;> simp [donor, reply, zero] <;> omega
    obtain ⟨rle, db, ds, rs, bal⟩ := facts
    have sm (n) (hn : n ∈ reply :: L) : n ≤ t :=
      (List.mem_cons.mp hn).elim (fun e => e.symm ▸ rs)
        (fun h => small n (List.mem_append_left _ h))
    have mg := perm.mem_iff.mp List.mem_cons_self
    have mf := perm.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)
    have fit (a) (ha : a ∈ j :: T) : r a ≤ c a := by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact Nat.le_trans rle (hz.1 _)
      exact fits pool jump vals (fun n h => small n (List.mem_append_left _ h))
        (fun k h => pool.room k (perm.mem_iff.mp (by simp [h]))) a ht
    have sum : ((j :: i :: (K ++ G)).map z).sum = z i + donor + ((j :: T).map r).sum := by
      rw [values.sum_nat]
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have total := order.sum_nat
      rw [List.sum_append, List.sum_cons, List.sum_nil] at total
      omega
    have cf := pool.room _ mf
    have := jump.low
    have := jump.room
    obtain ⟨x, y, D, ends, _, _, rest⟩ := complete hz jump pool places values sm off fit
      (pool.room _ mg) db ds (by omega) sum
    have := rest j (fun e => miss (e.symm ▸ mg)) (fun e => miss (e.symm ▸ mf))
    exact ⟨x, y, ⟨g, f, D, ends, mg, by omega, by omega⟩, rest⟩

/-- With ordered capacities the original donor can be reassigned. -/
theorem joint_rule (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (pool : Pool c z i j A K C G) (order : c i ≤ c j) (big : ∀ a ∈ K ++ G, c j ≤ c a) :
    Plays (j :: i :: (K ++ G)) z (fun x y =>
      ∃ g f D, Ends c z R u i j A t C (i :: (K ++ G)) x y g f D ∧
        c j ≤ c f ∧ y f = z j - 1) := by
  let V := j :: i :: (K ++ G)
  have high (a) (ha : a ∈ V) (ai : a ≠ i) : c j ≤ c a := by
    rcases List.mem_cons.mp ha with rfl | hi
    · exact Nat.le_refl _
    exact big a ((List.mem_cons.mp hi).resolve_left ai)
  have room (a) (ha : a ∈ V) : c i ≤ c a := by
    by_cases ai : a = i
    · exact Nat.le_of_eq (congrArg c ai.symm)
    exact Nat.le_trans order (high a ha ai)
  have sm (n) (hn : n ∈ G.map z) : n ≤ t := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    exact pool.small jump a ha
  have ji : j ≠ i := fun eq => (List.nodup_cons.mp pool.nd).1 (by simp [eq])
  have done (g f : Fin m) (U : List (Fin m)) (perm : (g :: f :: U).Perm V)
      (r : Row m) (vals : (U.map r).Perm (K.map z ++ G.map z)) (off : ∀ a, a ∉ V → r a = z a)
      (fi : f ≠ i) :
      ∃ x y D, Ends c z R u i j A t C (i :: (K ++ G)) x y g f D ∧ c j ≤ c f ∧
        y f = z j - 1 ∧ ∀ a, a ≠ g → a ≠ f → x a = r a ∧ y a = r a := by
    have cg := room g (perm.mem_iff.mp List.mem_cons_self)
    have cf := high f (perm.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)) fi
    have fit := fits pool jump vals sm (fun a ha => room a (perm.mem_iff.mp (by simp [ha])))
    have sum : (V.map z).sum = z i + z j + (U.map r).sum := by
      rw [vals.sum_nat]
      simp only [V, List.map_cons, List.sum_cons, List.map_append]
      omega
    obtain ⟨x, y, D, ends, _, yf, rest⟩ := complete hz jump pool perm vals sm off fit cg
      jump.pos (jump.small j ji jump.mj) (Nat.le_trans (hz.1 j) cf) sum
    exact ⟨x, y, D, ends, cf, yf, rest⟩
  apply play_pair (L := K.map z ++ G.map z) pool.nd (by simp)
  intro g f U perm r vals off
  by_cases fi : f = i
  · have clear := (List.nodup_cons.mp (perm.nodup_iff.mpr pool.nd)).1
    have gi : g ≠ i := fun eq => clear (by simp [eq, fi])
    obtain ⟨x, y, D, ends, cg, yg, rest⟩ := done f g U
      ((List.Perm.swap g f U).trans perm) r vals off gi
    exact ⟨x, y, ⟨f, g, D, ends, cg, yg⟩, fun a ag af => rest a af ag⟩
  obtain ⟨x, y, D, ends, cf, yf, rest⟩ := done g f U perm r vals off fi
  exact ⟨x, y, ⟨g, f, D, ends, cf, yf⟩, rest⟩

#print axioms marked_rule
#print axioms joint_rule

end Transfers.Triple.Jump
