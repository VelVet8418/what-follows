import BalanceStep

/-!
# A largest-capacity set after arbitrary previous replies

One adaptive question can replace one element of a capacity prefix.
The remaining prefix is again a set of the largest free capacities.
The transformed rows are feasible and preserve all previous replies.
-/
namespace Transfers.Balance

variable {m R : Nat} {c base : Row m} {Q E : List (Fin m)} {i j : Fin m}
  {P : Row m → Prop} {s : Row m → Row m}

/-- A set of largest unobserved capacities, with arbitrary tie-breaking. -/
structure Top (c : Row m) (E Q : List (Fin m)) : Prop where
  nd : Q.Nodup
  free : ∀ i ∈ Q, i ∉ E
  larger : ∀ j ∈ Q, ∀ i, i ∉ E → i ∉ Q → c i ≤ c j

def OpenRow (c : Row m) (R : Nat) (E : List (Fin m)) (base x : Row m) :=
  Feasible c R x ∧ Agree E base x

theorem least (c : Row m) (len : 0 < Q.length) :
    ∃ j ∈ Q, ∀ k ∈ Q, c j ≤ c k := by
  have nonempty : Q.map c ≠ [] := fun h => by
    have := congrArg List.length h
    simp only [List.length_map,List.length_nil] at this
    omega
  cases eq : (Q.map c).min? with
  | none => exact (nonempty (List.min?_eq_none_iff.mp eq)).elim
  | some a =>
    obtain ⟨mem,low⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
    exact ⟨j,hj,fun k hk => e.symm ▸ low _ (List.mem_map_of_mem hk)⟩

theorem next_top (top : Top c E Q) (j : Fin m)
    (choice : i = j ∨ (i ∉ Q ∧ ∀ k ∈ Q, c j ≤ c k)) :
    Top c (i::E) (Q.erase j) := by
  refine ⟨top.nd.erase _,?_,?_⟩
  · intro k hk mem
    obtain ⟨diff,inQ⟩ := top.nd.mem_erase_iff.mp hk
    rcases List.mem_cons.mp mem with e|prior
    · subst k
      rcases choice with eq|⟨off,_⟩
      · exact diff eq
      exact off inQ
    exact top.free k inQ prior
  intro k hk t free out
  have inQ := List.erase_subset hk
  by_cases eq : t = j
  · subst t
    rcases choice with eq|⟨_,low⟩
    · exact (free (List.mem_cons.mpr (.inl eq.symm))).elim
    exact low k inQ
  exact top.larger k inQ t (fun mem => free (List.mem_cons_of_mem _ mem))
    (fun mem => out (top.nd.mem_erase_iff.mpr ⟨eq,mem⟩))

/-- A single replacement, including the case of asking within the prefix. -/
structure Remap (P : Row m → Prop) (s : Row m → Row m) (c : Row m) (R : Nat)
    (E : List (Fin m)) (base : Row m) (Q : List (Fin m)) (i : Fin m)
    (W : List (Fin m)) (u tag : Row m → Row m) : Prop where
  length : W.length+1 = Q.length
  valid : ∀ x, P x → OpenRow c R E base (u x)
  stays : ∀ x, P x → P (tag x)
  inject : ∀ x y, P x → P y → u x = u y → s x = s y
  group : ∀ x y, P x → P y → Agree Q (s (tag x)) (s (tag y)) →
    u x i = u y i ∧ Agree W (u x) (u y)

theorem remap (nd : Q.Nodup) (member : j ∈ Q) (defer : j ∉ E) (fresh : i ∉ E)
    (choice : i = j ∨ (i ∉ Q ∧ c i ≤ c j))
    (ok : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ u tag, Remap P s c R E base Q i (Q.erase j) u tag := by
  have len : (Q.erase j).length+1 = Q.length := by
    have positive : 0 < Q.length := List.length_pos_of_mem member
    rw [List.length_erase_of_mem member]
    omega
  rcases choice with rfl | ⟨mem,le⟩
  · refine ⟨s,id,len,ok,fun _ h => h,fun _ _ _ _ e => e,?_⟩
    intro x y _ _ agree
    exact ⟨agree _ member,fun k hk => agree k (List.erase_subset hk)⟩
  have ne : i ≠ j := fun eq => mem (eq ▸ member)
  have hi : i ∉ Q.erase j := fun h => mem (List.erase_subset h)
  have hj : j ∉ Q.erase j := nd.not_mem_erase
  obtain ⟨u,tag,sw⟩ := exchange P s c R i j (Q.erase j) (fun x hx => (ok x hx).1)
    ne le hi hj
  refine ⟨u,tag,len,?_,sw.stays,sw.inject,?_⟩
  · intro x hx
    refine ⟨sw.valid x hx,?_⟩
    intro k hk
    have ki : k ≠ i := fun e => fresh (e ▸ hk)
    have kj : k ≠ j := fun e => defer (e ▸ hk)
    rw [sw.off x hx k ki kj]
    exact (ok x hx).2 k hk
  intro x y hx hy agree
  have sub : Agree (Q.erase j) (s (tag x)) (s (tag y)) :=
    fun k hk => agree k (List.erase_subset hk)
  refine ⟨sw.reply x y hx hy sub (agree _ member),?_⟩
  intro k hk
  have ki : k ≠ i := fun e => hi (e ▸ hk)
  have kj : k ≠ j := fun e => hj (e ▸ hk)
  rw [sw.off x hx k ki kj,sw.off y hy k ki kj]
  exact trans (sym (sw.common x hx)) (trans sub (sw.common y hy)) k hk

theorem drop_choice (top : Top c E Q) (len : 0 < Q.length) (fresh : i ∉ E) :
    ∃ j ∈ Q, (i = j ∨ (i ∉ Q ∧ c i ≤ c j)) ∧ Top c (i::E) (Q.erase j) := by
  by_cases mem : i ∈ Q
  · exact ⟨i,mem,.inl rfl,next_top top i (.inl rfl)⟩
  obtain ⟨j,member,low⟩ := least c len
  exact ⟨j,member,.inr ⟨mem,top.larger j member i fresh mem⟩,
    next_top top j (.inr ⟨mem,low⟩)⟩

theorem split (top : Top c E Q) (len : 0 < Q.length) (fresh : i ∉ E)
    (ok : ∀ x, P x → OpenRow c R E base (s x)) :
    ∃ W u tag, Top c (i::E) W ∧ Remap P s c R E base Q i W u tag := by
  obtain ⟨j,mem,choice,after⟩ := drop_choice top len fresh
  obtain ⟨u,tag,cut⟩ := remap top.nd mem (top.free j mem) fresh choice ok
  exact ⟨_,u,tag,after,cut⟩

#print axioms remap
#print axioms split
end Transfers.Balance
