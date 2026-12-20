import DimJointEnd

/-!
# The extra move in a partially observed joint group
-/

namespace Transfers.Dimension

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
  {A H Q G U W K F B : List (Fin m)} {i j : Fin m} {hold : Bool}

theorem beyond (nt : U.Nodup) (large : d + 2 ≤ U.length) (bound : Q.length ≤ d)
    (paid : OneFree B Q) : ∃ a ∈ U, a ∉ B ∧ a ∉ Q := by
  obtain ⟨w,_,sub⟩ := paid
  obtain ⟨a,ha,miss⟩ := untouched (Q := w :: Q) nt (by rw [List.length_cons]; omega)
  exact ⟨a,ha,fun h => miss (sub h),fun h => miss (List.mem_cons_of_mem _ h)⟩

theorem spare (nb : B.Nodup) (nu : U.Nodup) (sep : ∀ a ∈ U, a ∉ B)
    (size : d + 2 ≤ B.length + U.length) (bound : Q.length ≤ d)
    (paid : OneFree B Q) : ¬ U ⊆ Q := by
  have nd : (B ++ U).Nodup := List.nodup_append.mpr
    ⟨nb,nu,fun a ha b hb eq => sep b hb (eq ▸ ha)⟩
  obtain ⟨a,ha,ab,aq⟩ := beyond nd (by rw [List.length_append]; exact size) bound paid
  exact fun h => aq (h ((List.mem_append.mp ha).resolve_left ab))

theorem sparse_open
    (hz : Feasible c R z) (jump : Cross c z h u i j A s)
    (second : Cross c (other c z) k v j i H t)
    (ij : i ≠ j) (ng : G.Nodup) (nu : U.Nodup)
    (g : ∀ a ∈ G, a ≠ i ∧ a ≠ j ∧ a ∉ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a)
    (part : ∀ a ∈ U, a ∈ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a)
    (split : (K ++ F).Perm A) (tied : ∀ a ∈ K, a ∈ U ∧ z a = s)
    (allties : ∀ a ∈ U, z a = s → a ∈ K)
    (fit : s ≤ c j) (flex : hold = true → z i + 1 ≤ c j ∧ c j ≤ c i)
    (size : d ≤ G.length + U.length + (if hold then 1 else 0))
    (nq : Q.Nodup) (bound : Q.length ≤ d) (outer : Rule m)
    (outside : ∀ A' a C', Q = A' ++ a :: C' → a ∉ i :: j :: (K ++ G) → z a = outer A' a)
    (recipient : ∀ B, B = i :: j :: (K ++ G) → B.Nodup → OneFree B Q →
      ∃ a, a ∉ F ∧ a ∉ B ∧ a ∉ Q ∧ z a < s ∧ z a < c a) :
    OpenAt c R (voteN c h k u v)
      (pairRule (i :: j :: (K ++ G)) (K.map z ++ G.map z) i j
        (z i+1) (z j-1) hold outer) Q := by
  have move : ∀ a ∈ K, a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a ∧ z a = s := by
    intro a ha
    obtain ⟨au,eq⟩ := tied a ha
    obtain ⟨_,miss,rp,rq⟩ := part a au
    exact ⟨miss,rp,rq,eq⟩
  obtain ⟨plan,big⟩ := prepare_plan hz jump second ij ng g split move fit
  let B := i :: j :: (K ++ G)
  let J := i :: j :: (U ++ G)
  have nd : J.Nodup := by
    have ig : i ∉ G := fun h => (g i h).1 rfl
    have jg : j ∉ G := fun h => (g j h).2.1 rfl
    have iu : i ∉ U := fun h => jump.mi (part i h).1
    have ju : j ∉ U := fun h => jump.mj (part j h).1
    refine List.nodup_cons.mpr ⟨by simp [ij,iu,ig],List.nodup_cons.mpr ⟨by simp [ju,jg],
      List.nodup_append.mpr ⟨nu,ng,?_⟩⟩⟩
    exact fun a ha b hb eq => (g b hb).2.2.1 (eq ▸ (part a ha).1)
  apply plan_open plan (by simp) (by simp) ij jump.room big _ nq outer outside
  · intro paid exhausted
    have free : ∃ a ∈ J, a ∉ B ∧ a ∉ Q := by
      have count : J.length = G.length + U.length + 2 := by
        simp only [J,List.length_cons,List.length_append]
        omega
      cases hold with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at size
        exact beyond nd (by omega) bound paid
      | true =>
        simp only [↓reduceIte] at size
        obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nd (by omega)
        exact ⟨a,ha,fun h => aq (exhausted rfl h),aq⟩
    obtain ⟨a,ha,ab,aq⟩ := free
    have au : a ∈ U := by
      simp only [J,List.mem_cons,List.mem_append] at ha
      simp only [B,List.mem_cons,List.mem_append,not_or] at ab
      exact ((ha.resolve_left ab.1).resolve_left ab.2.1).resolve_right ab.2.2.2
    have ak : a ∉ K := fun e => ab (by simp [B,e])
    have aa := (part a au).1
    have af := (List.mem_append.mp (split.mem_iff.mpr aa)).resolve_left ak
    have ne : z a ≠ s := fun e => ak (allties a au e)
    have := jump.high a aa
    exact ⟨a,af,ab,aq,by omega⟩
  · exact recipient _ rfl plan.nd
  · intro h a ha
    obtain ⟨fit',ge⟩ := flex h
    by_cases ai : a = i
    · subst a
      exact ⟨jump.room,ge⟩
    by_cases aj : a = j
    · subst a
      exact ⟨fit',Nat.le_refl _⟩
    exact big a ha ai aj

end Transfers.Dimension
