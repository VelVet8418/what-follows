import LeaderReplay

/-!
# Removing forced excess at one column

At the reduced row total, suppose the distinguished entry dominates
all but at most h-1 of the other positions. Adding mass there shifts
the h-peak by exactly the amount added.
-/
namespace Transfers.Leader

variable {m h d b : Nat} {x y c : Row m} {j : Fin m}
variable {u : Int} {E W : List (Fin m)}

def addAt (j : Fin m) (d : Nat) (x : Row m) : Row m :=
  fun i => if i = j then x i + d else x i

def subAt (j : Fin m) (d : Nat) (x : Row m) : Row m :=
  fun i => if i = j then x i - d else x i

@[simp] theorem here : addAt j d x j = x j + d := by simp [addAt]

theorem away {i : Fin m} (ne : i ≠ j) : addAt j d x i = x i := by simp [addAt,ne]

theorem sum_hit (hj : j ∈ W) (nd : W.Nodup) :
    (W.map (addAt j d x)).sum = (W.map x).sum + d := by
  have eq : (W.erase j).map (addAt j d x) = (W.erase j).map x :=
    List.map_congr_left fun i hi => away (fun e => nd.not_mem_erase (e ▸ hi))
  rw [Batch.list_mass (addAt j d x) hj,Batch.list_mass x hj,eq,here]
  omega

theorem total_add (x : Row m) (j : Fin m) (d : Nat) :
    total (addAt j d x) = total x + d := sum_hit (List.mem_finRange j) (List.nodup_finRange _)

def rest (c : Row m) (j : Fin m) := (((List.finRange m).erase j).map c).sum

theorem total_rest (c : Row m) (j : Fin m) : total c = c j + rest c j :=
  Batch.list_mass c (List.mem_finRange j)

theorem tail_le (le : ∀ i, i ≠ j → x i ≤ c i) : rest x j ≤ rest c j :=
  mass_sum_le (fun i hi => le i (fun e => (List.nodup_finRange m).not_mem_erase (e ▸ hi)))

/-- E covers all other positions with capacity above b. -/
structure Cut (c : Row m) (j : Fin m) (h b : Nat) (E : List (Fin m)) : Prop where
  few : E.length < h
  low : ∀ i, i ≠ j → i ∉ E → c i ≤ b

theorem peak_shift (cut : Cut c j h b E) (le : ∀ i, x i ≤ c i)
    (enough : d = 0 ∨ b ≤ x j) :
    AboveN (addAt j d x) h (u + ↑d) ↔ AboveN x h u := by
  constructor
  · rintro ⟨W,nd,len,high⟩
    refine ⟨W,nd,len,?_⟩
    by_cases hj : j ∈ W
    · rw [sum_hit hj nd] at high
      omega
    have eq := List.map_congr_left (l := W) (f := addAt j d x) (g := x)
      (fun _ hi => away (fun e => hj (e ▸ hi)))
    rw [eq] at high
    omega
  rintro ⟨W,nd,len,high⟩
  rcases enough with rfl | big
  · exact ⟨W,nd,len,by simpa [show addAt j 0 x = x by funext a; simp [addAt]] using high⟩
  by_cases hj : j ∈ W
  · exact ⟨W,nd,len,by rw [sum_hit hj nd]; omega⟩
  obtain ⟨i,hi,miss⟩ := untouched (Q := E) nd (by rw [len]; exact cut.few)
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have low := Nat.le_trans (le i) (cut.low i ij miss)
  have hole : j ∉ W.erase i := fun h => hj (List.mem_of_mem_erase h)
  have fresh := List.nodup_cons.mpr ⟨hole,nd.erase i⟩
  refine ⟨j :: W.erase i,fresh,(List.perm_cons_erase hi).length_eq.symm.trans len,?_⟩
  rw [sum_hit List.mem_cons_self fresh,List.map_cons,List.sum_cons]
  rw [Batch.list_mass x hi] at high
  omega

#print axioms peak_shift

end Transfers.Leader
