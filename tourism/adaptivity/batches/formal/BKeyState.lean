import BKeyPlay

/-!
# Assigning replies from a remaining mass

At most one place j has capacity below t+1. A movable companion A can
still be owed, and there may be two candidates one of which must be zero.
Each of these obligations reserves t units of the available capacity.
Always leave at least t+1 units besides the companion for the final pair.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c z r : Row m} {R A t S w : Nat} {u : Int}
variable {V F : List (Fin m)} {a j h h' l i : Fin m} {mobile held : Bool}

def due (flag : Bool) (n : Nat) := if flag then n else 0

@[simp] theorem due_yes (n : Nat) : due true n = n := rfl
@[simp] theorem due_no (n : Nat) : due false n = 0 := rfl

structure Limits (c : Row m) (u : Int) (V : List (Fin m)) (j : Fin m) (A t : Nat) : Prop where
  pos : ∀ i, 0 < c i
  high : ∀ i ∈ V, i ≠ j → t + 1 ≤ c i
  order : t ≤ A
  tpos : 1 ≤ t
  cap : (↑(A + t) : Int) = u

/-- A blank entry is kept at zero until an answer is assigned to it. -/
structure Board (c z : Row m) (V F : List (Fin m)) (r : Row m) : Prop where
  nd : F.Nodup
  sub : F ⊆ V
  box : ∀ k, r k ≤ c k
  blank : ∀ k ∈ F, r k = 0
  off : ∀ k, k ∉ V → r k = z k

/-- If h = h', there is no zero requirement. Otherwise the first of
    these two places to be asked receives zero. -/
structure Mark (j h h' : Fin m) (F : List (Fin m)) (r : Row m) (held : Bool) : Prop where
  waiting : held = true → h ≠ h' ∧ h ∈ F ∧ h' ∈ F ∧ h ≠ j ∧ h' ≠ j
  fixed : held = false → h = h' ∨ (h ∉ F ∧ r h = 0) ∨ (h' ∉ F ∧ r h' = 0)

/-- While the companion is still owed, at least three free places remain
    in addition to any outstanding zero or low-capacity question. -/
structure Companion (V F : List (Fin m)) (r : Row m) (a j l : Fin m)
    (A t : Nat) (mobile held : Bool) : Prop where
  waiting : mobile = true → A ≤ t + 1 ∧
    3 + due held 1 + (if j ∈ F then 1 else 0) ≤ F.length
  fixed : mobile = false → l ∉ F ∧ r l = A ∧ (l = a ∨ l ∈ V) ∧ (t + 1 < A → l = a)
  small : ∀ k, mobile = true ∨ k ≠ l → r k ≤ t

structure State (c z : Row m) (R : Nat) (V F : List (Fin m)) (a j h h' l : Fin m)
    (A t S : Nat) (mobile held : Bool) (r : Row m) : Prop extends Board c z V F r where
  mark : Mark j h h' F r held
  owner : Companion V F r a j l A t mobile held
  mass : total r + S + due mobile A = R
  lower : t + 1 ≤ S
  upper : S = t + 1 ∨ S + due mobile t + due held t ≤ H c F t

theorem total_answer (blank : r i = 0) (w : Nat) :
    total (answerAt r i w) = total r + w := by
  let D := (List.finRange m).erase i
  have same : D.map (answerAt r i w) = D.map r := by
    apply List.map_congr_left
    intro k hk
    have ne : k ≠ i := fun e => (List.nodup_finRange m).not_mem_erase (e ▸ hk)
    simp [answerAt, ne]
  unfold total
  rw [list_mass (answerAt r i w) (List.mem_finRange i), list_mass r (List.mem_finRange i)]
  change answerAt r i w i + (D.map (answerAt r i w)).sum = r i + (D.map r).sum + w
  rw [same, blank]
  simp [answerAt, Nat.add_comm]

theorem Board.assign (b : Board c z V F r) (hi : i ∈ F) (fit : w ≤ c i) :
    Board c z V (F.erase i) (answerAt r i w) := by
  refine ⟨b.nd.erase i, fun _ hk => b.sub (List.mem_of_mem_erase hk), ?_, ?_, ?_⟩
  · intro k
    by_cases e : k = i
    · subst k
      simpa [answerAt] using fit
    · simpa [answerAt, e] using b.box k
  · intro k hk
    obtain ⟨ne, hf⟩ := b.nd.mem_erase_iff.mp hk
    simp [answerAt, ne, b.blank k hf]
  · intro k hk
    have ne : k ≠ i := fun e => hk (e ▸ b.sub hi)
    simp [answerAt, ne, b.off k hk]

private theorem Mark.keep (g : Mark j h h' F r held) (hi : i ∈ F)
    (skip : ¬ (held = true ∧ (i = h ∨ i = h'))) (w : Nat) :
    Mark j h h' (F.erase i) (answerAt r i w) held := by
  constructor
  · intro live
    obtain ⟨ne, hm, hm', hj, hj'⟩ := g.waiting live
    have first : h ≠ i := fun e => skip ⟨live, .inl e.symm⟩
    have second : h' ≠ i := fun e => skip ⟨live, .inr e.symm⟩
    exact ⟨ne, (List.mem_erase_of_ne first).mpr hm,
      (List.mem_erase_of_ne second).mpr hm', hj, hj'⟩
  · intro done
    have stable (k) (hk : k ∉ F) (zero : r k = 0) :
        k ∉ F.erase i ∧ answerAt r i w k = 0 := by
      have ki : k ≠ i := fun e => hk (e ▸ hi)
      exact ⟨fun hm => hk (List.mem_of_mem_erase hm), by simp [answerAt, ki, zero]⟩
    rcases g.fixed done with e | ⟨hm, hz⟩ | ⟨hm, hz⟩
    · exact .inl e
    · exact .inr (.inl (stable _ hm hz))
    · exact .inr (.inr (stable _ hm hz))

private theorem Mark.give (nd : F.Nodup) (choice : i = h ∨ i = h') :
    Mark j h h' (F.erase i) (answerAt r i 0) false := by
  refine ⟨by simp, fun _ => ?_⟩
  have free : i ∉ F.erase i := nd.not_mem_erase
  rcases choice with rfl | rfl
  · exact .inr (.inl ⟨free, by simp [answerAt]⟩)
  · exact .inr (.inr ⟨free, by simp [answerAt]⟩)

private theorem Companion.keep {held' : Bool} (o : Companion V F r a j l A t mobile held)
    (hi : i ∈ F) (low : w ≤ t)
    (size : mobile = true →
      3 + due held' 1 + (if j ∈ F.erase i then 1 else 0) ≤ (F.erase i).length) :
    Companion V (F.erase i) (answerAt r i w) a j l A t mobile held' := by
  refine ⟨fun live => ⟨(o.waiting live).1, size live⟩, ?_, ?_⟩
  · intro done
    obtain ⟨miss, value, whereAt, fixed⟩ := o.fixed done
    have ne : l ≠ i := fun e => miss (e ▸ hi)
    exact ⟨fun he => miss (List.mem_of_mem_erase he), by simp [answerAt, ne, value],
      whereAt, fixed⟩
  · intro k hk
    by_cases e : k = i
    · simp [answerAt, e, low]
    · simpa [answerAt, e] using o.small k hk

private theorem Companion.place (o : Companion V F r a j l A t true held)
    (nd : F.Nodup) (hi : i ∈ V) :
    Companion V (F.erase i) (answerAt r i A) a j i A t false held := by
  refine ⟨by simp, fun _ => ⟨nd.not_mem_erase, by simp [answerAt], .inr hi,
    fun h => False.elim (Nat.not_le_of_gt h (o.waiting rfl).1)⟩, ?_⟩
  intro k hk
  have ne := hk.resolve_left (by simp)
  simpa [answerAt, ne] using o.small k (.inl rfl)

/-- One online step. The greedy ordinary answer uses as much mass as possible
    up to the effective capacity while reserving t+1 for the final pair. -/
theorem State.advance (lim : Limits c u V j A t)
    (st : State c z R V F a j h h' l A t S mobile held r) (hi : i ∈ F) :
    ∃ w l' S' mobile' held',
      State c z R V (F.erase i) a j h h' l' A t S' mobile' held' (answerAt r i w) := by
  have split : H c F t = min (c i) t + H c (F.erase i) t :=
    list_mass (fun k => min (c k) t) hi
  have len := List.length_erase_of_mem hi
  have mass := st.mass
  have upper := st.upper
  have lower := st.lower
  have add := total_answer (st.blank i hi)
  by_cases reserve : held = true ∧ (i = h ∨ i = h')
  · obtain ⟨rfl, special⟩ := reserve
    have count (live : mobile = true) :
        3 + due false 1 + (if j ∈ F.erase i then 1 else 0) ≤ (F.erase i).length := by
      have old := (st.owner.waiting live).2
      have still : j ∈ F.erase i → j ∈ F := fun e => List.mem_of_mem_erase e
      simp only [due_no, due_yes] at old ⊢
      by_cases hj : j ∈ F
      · rw [ite_eq_left hj] at old
        split <;> omega
      · have hj' : j ∉ F.erase i := fun h => hj (still h)
        rw [ite_eq_right hj] at old
        rw [ite_eq_right hj']
        omega
    refine ⟨0, l, S, mobile, false, st.toBoard.assign hi (Nat.zero_le _),
      Mark.give st.nd special, st.owner.keep hi (Nat.zero_le _) count, ?_, lower, ?_⟩
    · rw [add 0, Nat.add_zero]
      exact mass
    · simp only [due_no, due_yes] at upper ⊢
      omega
  by_cases take : mobile = true ∧ i ≠ j
  · obtain ⟨rfl, ne⟩ := take
    have high := lim.high i (st.sub hi) ne
    have fit := (st.owner.waiting rfl).1
    refine ⟨A, i, S, false, held, st.toBoard.assign hi (by omega),
      st.mark.keep hi reserve A, st.owner.place st.nd (st.sub hi), ?_, lower, ?_⟩
    · rw [add A]
      simp only [due_yes, due_no] at mass ⊢
      omega
    · simp only [due_yes, due_no] at upper ⊢
      omega
  let w := min (S - (t + 1)) (min (c i) t)
  have count (live : mobile = true) :
      3 + due held 1 + (if j ∈ F.erase i then 1 else 0) ≤ (F.erase i).length := by
    have e : i = j := Decidable.byContradiction fun ne => take ⟨live, ne⟩
    subst i
    have old := (st.owner.waiting live).2
    simp only [ite_eq_left hi, ite_eq_right st.nd.not_mem_erase] at old ⊢
    omega
  have bounded : w ≤ c i ∧ w ≤ t := by unfold w; omega
  refine ⟨w, l, S - w, mobile, held, st.toBoard.assign hi bounded.1,
    st.mark.keep hi reserve w, st.owner.keep hi bounded.2 count, ?_, ?_, ?_⟩
  · rw [add w]
    unfold w
    omega
  · unfold w
    omega
  · unfold w
    omega

#print axioms State.advance

end Transfers.Batch.Key
