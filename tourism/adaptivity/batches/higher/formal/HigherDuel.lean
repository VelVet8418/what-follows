import HigherRigidity

/-!
# Choosing between two sets that differ in a single column

The first question in the difference chooses the set omitting that
column. A common reply is required only until that first question.
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c x : Row m} {R d : Nat} {f : Row m → Bool}
  {S Q : List (Fin m)} {a b : Fin m} {r t : Rule m}

def compatible (a b : Fin m) (r t : Rule m) : Prop :=
  ∀ P i, a ∉ P ++ [i] → b ∉ P ++ [i] → r P i = t P i

def choose_first (a b : Fin m) (Q : List (Fin m)) :=
  (seen [a,b] Q).head? = some a

private theorem first_mem (first : choose_first a b Q) : a ∈ Q := by
  unfold choose_first at first
  have mem : a ∈ seen [a,b] Q := by
    cases e : seen [a,b] Q with
    | nil => simp [e] at first
    | cons i L => simp [e] at first; simp [first]
  exact (mem_seen.mp mem).1

private theorem second_mem (first : ¬ choose_first a b Q) (aq : a ∈ Q) : b ∈ Q := by
  have mem : a ∈ seen [a,b] Q := mem_seen.mpr ⟨aq,by simp⟩
  unfold choose_first at first
  cases e : seen [a,b] Q with
  | nil => simp [e] at mem
  | cons i L =>
    have hit : i ∈ seen [a,b] Q := by simp [e]
    obtain ⟨iq,pair⟩ := mem_seen.mp hit
    simp at pair
    exact (pair.resolve_left (fun h => first (by simp [e,h]))) ▸ iq

private theorem decide_rule (agree : compatible a b r t)
    (run : Follows (if (seen [a,b] Q).head? = some a then t else r) Q x) :
    Follows (fun P i => if (seen [a,b] (P ++ [i])).head? = some a then t P i else r P i) Q x := by
  intro P i L eq
  rw [run P i L eq]
  have split : seen [a,b] Q = seen [a,b] (P ++ [i]) ++ seen [a,b] L := by
    rw [show Q = P ++ [i] ++ L by simp [eq]]
    simp only [seen,List.filter_append]
  cases e : seen [a,b] (P ++ [i]) with
  | nil =>
    have an : a ∉ P ++ [i] := fun h => by
      have mem : a ∈ seen [a,b] (P ++ [i]) := mem_seen.mpr ⟨h,by simp⟩
      simp [e] at mem
    have bn : b ∉ P ++ [i] := fun h => by
      have mem : b ∈ seen [a,b] (P ++ [i]) := mem_seen.mpr ⟨h,by simp⟩
      simp [e] at mem
    split <;> simp [agree P i an bn]
  | cons j B =>
    rw [e] at split
    simp only [split,List.cons_append,List.head?_cons]
    split <;> simp_all

def Requires (c : Row m) (R : Nat) (f : Row m → Bool) (d : Nat)
    (S : List (Fin m)) (r : Rule m) : Prop :=
  ∀ Q, Q.Nodup → Q.length ≤ d → ¬ S ⊆ Q → OpenAt c R f r Q

theorem duel (ok : AdaptiveAtMost c R f d)
    (nd : S.Nodup) (len : S.length+1=d) (as' : a ∉ S) (bs : b ∉ S) (ab : a ≠ b)
    (agree : compatible a b r t)
    (ra : Requires c R f d (a :: S) r) (rb : Requires c R f d (b :: S) t) : False := by
  apply obstruction ok (fun P i =>
    if (seen [a,b] (P ++ [i])).head? = some a then t P i else r P i)
  intro Q nq bound
  have no : ¬ a :: b :: S ⊆ Q := by
    intro sub
    have large : (a :: b :: S).Nodup := by simp [ab,as',bs,nd]
    have := large.length_le_of_subset sub
    simp only [List.length_cons] at this
    omega
  have step : OpenAt c R f (if (seen [a,b] Q).head? = some a then t else r) Q := by
    split
    next first =>
      apply rb Q nq bound
      intro sub
      exact no fun {_} h => (List.mem_cons.mp h).elim
        (fun e => e ▸ first_mem first) (fun e => sub e)
    next first =>
      apply ra Q nq bound
      intro sub
      have bq := second_mem first (sub List.mem_cons_self)
      apply no
      intro i hi
      rcases List.mem_cons.mp hi with e | hit
      · exact e ▸ sub List.mem_cons_self
      exact (List.mem_cons.mp hit).elim (fun e => e ▸ bq)
        (fun e => sub (List.mem_cons_of_mem a e))
  obtain ⟨x,y,hx,hy,ne,run,same⟩ := step
  exact ⟨x,y,hx,hy,ne,decide_rule agree run,same⟩

end Transfers.Higher
