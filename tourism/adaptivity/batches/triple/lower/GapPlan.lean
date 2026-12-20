import GapClass

/-!
# A tree and a fixed list

A positive gate sends us to B and O. Otherwise the sum on A tells us
which one of the two blocks to read. If neither sum fits, reject.
-/
namespace Transfers.Gap.Board

variable {m : Nat} {s : Board m} {x y : Row m}

private def mask (q : List (Fin m)) (x : Row m) : Row m :=
  fun i => if i ∈ q then x i else 0

private theorem mask_ok (q : List (Fin m)) (x : Row m) : Agree q (mask q x) x := by
  intro i h
  simp [mask,h]

private theorem agree_two (o : Agree s.O x y) : s.Two x ↔ s.Two y := by
  constructor <;> rintro ⟨i,h,e⟩
  · exact ⟨i,h,(o i h).symm.trans e⟩
  · exact ⟨i,h,(o i h).trans e⟩

private theorem agree_full (b : Agree s.B x y) : s.FullExcept x ↔ s.FullExcept y := by
  constructor <;> rintro ⟨i,h,e⟩
  · exact ⟨i,h,fun j hj ne => (b j hj).symm.trans (e j hj ne)⟩
  · exact ⟨i,h,fun j hj ne => (b j hj).trans (e j hj ne)⟩

private theorem agree_empty (b : Agree s.B x y) :
    (∀ i ∈ s.B, x i = 0) ↔ (∀ i ∈ s.B, y i = 0) :=
  ⟨fun z i hi => (b i hi).symm.trans (z i hi),fun z i hi => (b i hi).trans (z i hi)⟩

theorem fixed_upper (s : Board m) : Sufficient s.c s.R s.answer s.active := by
  intro x y hx hy h
  have g := h s.g (List.mem_append.mpr (.inl (s.in_core.mpr (.inr (.inr rfl)))))
  have a : Agree s.A x y := fun i hi => h i
    (List.mem_append.mpr (.inl (s.in_core.mpr (.inr (.inl hi)))))
  have b : Agree s.B x y := fun i hi => h i
    (List.mem_append.mpr (.inl (s.in_core.mpr (.inl hi))))
  have o : Agree s.O x y := fun i hi => h i (List.mem_append.mpr (.inr hi))
  rw [Bool.eq_iff_iff]
  change s.Yes x ↔ s.Yes y
  rw [classifies hx,classifies hy]
  unfold Test
  simp only [g,List.map_congr_left a,agree_empty b,agree_full b,agree_two o]

private def readBlock (q : List (Fin m)) (next : Row m → Tree m) : Tree m :=
  match q with
  | [] => next (fun _ => 0)
  | i :: rest =>
    .ask i (fun a => readBlock rest (fun x => next (fun k => if k = i then a else x k)))

private theorem runBlock (q : List (Fin m)) (next : Row m → Tree m) (x : Row m) :
    (readBlock q next).eval x = (next (mask q x)).eval x ∧
    (readBlock q next).path x = q ++ (next (mask q x)).path x := by
  induction q generalizing next with
  | nil => exact ⟨rfl,rfl⟩
  | cons i q ih =>
    have step := ih (fun u => next (fun k => if k = i then x i else u k))
    have eq : (fun k => if k = i then x i else mask q x k) = mask (i :: q) x := by
      funext k
      by_cases e : k = i <;> simp [mask,e]
    rw [eq] at step
    exact ⟨step.1,congrArg (List.cons i) step.2⟩

private noncomputable def leaf (P : Prop) : Tree m := by
  classical
  exact .leaf (decide P)

private theorem output (P : Prop) (x : Row m) : (leaf P).eval x = true ↔ P := by
  classical
  simp [leaf,Tree.eval]

private theorem leafpath (P : Prop) (x : Row m) : (leaf P).path x = [] := rfl

noncomputable def plan (s : Board m) : Tree m :=
  .ask s.g (fun gate =>
    if gate = 0 then
      readBlock s.A (fun a =>
        if (s.A.map a).sum = s.S then
          readBlock s.B (fun b => leaf (∀ i ∈ s.B, b i = 0))
        else readBlock s.O (fun o => leaf ((s.A.map a).sum + 1 = s.S ∧ s.Two o)))
    else readBlock (s.B ++ s.O) (fun z => leaf (gate = 3 ∧ s.FullExcept z ∧ s.Two z)))

theorem plan_correct (s : Board m) (x : Row m) (hx : s.OK x) :
    s.plan.eval x = s.answer x ∧ (s.plan.path x).length ≤ s.depth := by
  have sum : s.A.map (mask s.A x) = s.A.map x := List.map_congr_left (mask_ok _ _)
  have le := s.lenO
  rw [Bool.eq_iff_iff]
  change (s.plan.eval x = true ↔ s.Yes x) ∧ _
  rw [classifies hx]
  unfold Test plan depth
  rw [Tree.eval,Tree.path]
  by_cases g : x s.g = 0
  · simp only [g,↓reduceIte,(runBlock _ _ _).1,(runBlock _ _ _).2,sum]
    by_cases t : (s.A.map x).sum = s.S
    · simp only [t,↓reduceIte,(runBlock _ _ _).1,(runBlock _ _ _).2,output,leafpath,
        agree_empty (s := s) (mask_ok s.B x),List.length_cons,List.length_append,
        List.length_nil,s.lenA,s.lenB]
      exact ⟨by simp,by omega⟩
    · simp only [t,↓reduceIte,(runBlock _ _ _).1,(runBlock _ _ _).2,output,leafpath,
        agree_two (s := s) (mask_ok s.O x),List.length_cons,List.length_append,
        List.length_nil,s.lenA]
      exact ⟨by simp,by omega⟩
  · have b : Agree s.B (mask (s.B ++ s.O) x) x :=
      fun i h => mask_ok _ _ i (List.mem_append.mpr (.inl h))
    have o : Agree s.O (mask (s.B ++ s.O) x) x :=
      fun i h => mask_ok _ _ i (List.mem_append.mpr (.inr h))
    simp only [g,↓reduceIte,(runBlock _ _ _).1,(runBlock _ _ _).2,output,leafpath,
      agree_full b,agree_two o,List.length_cons,List.length_append,List.length_nil,s.lenB]
    exact ⟨trivial,by omega⟩

theorem tree_upper (s : Board m) : AdaptiveAtMost s.c s.R s.answer s.depth :=
  ⟨s.plan,fun x h => (s.plan_correct x h).1,fun x h => (s.plan_correct x h).2⟩

#print axioms fixed_upper
#print axioms plan_correct
#print axioms tree_upper

end Transfers.Gap.Board
