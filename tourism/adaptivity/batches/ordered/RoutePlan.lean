import RouteFinish
import RoutePass

/-!
# From a route scan to the two upper bounds

A scanner need only visit the whole selected route. Its Boolean
output plays no role. The last list depends on the route capacity
and the sum already seen there.
-/
namespace Transfers.OrderedGap.Board
open Gap
variable {m : Nat} {d : Board m} {x y z : Row m}
  {P q Q : List (Fin m)} {j : Fin m}

/-- A bounded search on high columns, specified only on route supports. -/
def Scans (d : Board m) (t : Tree m) :=
  ∀ P, d.Route P → ∀ x : Row m, (∀ i ∈ d.H, i ∈ P ↔ 0 < x i) →
    P ⊆ t.path x ∧ (t.path x).Nodup ∧ t.path x ⊆ d.H ∧
    (t.path x).length ≤ d.s + d.Z.length ∧
    (d.Primary P → (t.path x).length ≤ d.s)

/-- Passing rows agreeing on the discovered route have the same
high support. Its order in a witness is immaterial. -/
theorem Shape.shared (a : Shape d x P j) (hy : d.OK y) (yes : d.Yes y)
    (eq : Agree P x y) : ∃ k, Shape d y P k := by
  obtain ⟨B,k,u⟩ := shape hy yes
  have sub : P ⊆ B := by
    intro i hi
    apply (u.support i (a.route.sub hi)).mpr
    rw [← eq i hi]
    exact a.high i hi
  have rev := reverse_sub a.route.nd sub (by simp [a.route.len,u.route.len])
  have same (v : Row m) : (P.map v).sum = (B.map v).sum :=
    Nat.le_antisymm (mass_sub a.route.nd sub v) (mass_sub u.route.nd rev v)
  refine ⟨k,a.route,u.out,u.pos,fun i h => u.high i (sub h),?_,?_,?_⟩
  · intro i off
    exact u.off i fun h => off (List.mem_cons.mpr ((List.mem_cons.mp h).imp_right
      fun hb => rev hb))
  · rw [same]; exact u.sum
  · intro h
    unfold Primary
    rw [same]; exact u.restrict h

/-- Three sufficient sets of observations. -/
structure ReadEnough (d : Board m) (P Q : List (Fin m)) (x : Row m) : Prop where
  route : P ⊆ Q
  full : (P.map x).sum = d.S → d.core ⊆ Q
  main : (P.map x).sum ≠ d.S → d.Primary P → d.middle ⊆ Q
  alt : (P.map x).sum ≠ d.S → ¬d.Primary P → d.O ⊆ Q

theorem Shape.certify (a : Shape d x P j) (seen : ReadEnough d P Q x)
    (hy : d.OK y) (yes : d.Yes y) (eq : Agree P x y)
    (hz : d.OK z) (same : Agree Q y z) : d.Yes z := by
  obtain ⟨k,u⟩ := a.shared hy yes eq
  have pxy : P.map x = P.map y := List.map_congr_left eq
  have pyz : P.map y = P.map z := List.map_congr_left (fun _ h => same _ (seen.route h))
  have bound := mass_sum_le (U := P) (x := y) (y := d.c) (fun i _ => hy.1 i)
  have mass := u.sum
  by_cases paid : (P.map x).sum = d.S
  · rw [pxy] at paid
    have out : k ∉ d.core := by
      intro inside
      have := u.restrict ((List.mem_append.mp inside).resolve_left u.out)
      unfold Primary at this
      omega
    have floor := mass_sub a.route.nd a.route.core y
    have cap := Batch.subtotal_le (List.nodup_cons.mpr ⟨out,d.ndC⟩) y
    rw [List.map_cons,List.sum_cons,hy.2,R] at cap
    have core : d.core.map y = d.core.map z := List.map_congr_left
      (fun _ h => same _ (seen.full (by rw [pxy,paid]) h))
    exact pass_full hz a.route (by rw [← pyz,paid]) (by rw [← core]; omega)
  have two : 2 ≤ y k := by
    rw [pxy] at paid
    have := u.pos
    omega
  have inO : k ∈ d.Z ∨ k ∈ d.O := by
    rcases d.cover k with h | h
    · exact .inl ((List.mem_append.mp h).resolve_left u.out)
    rcases List.mem_append.mp h with h | h
    · exact .inr h
    have := hy.1 k
    have := d.cl k h
    omega
  have read : k ∈ Q := by
    by_cases first : d.Primary P
    · exact seen.main paid first (List.mem_append.mpr inO)
    exact seen.alt paid first (inO.resolve_left (fun h => first (u.restrict h)))
  exact pass hz a.route u.out u.restrict (by rw [← same _ read,← pyz]; exact mass)

theorem fixed_upper (d : Board m) : Sufficient d.c d.R d.vote d.active := by
  have one (x y : Row m) (hx : d.OK x) (hy : d.OK y)
      (h : Agree d.active x y) (yes : d.Yes x) : d.Yes y := by
    obtain ⟨P,j,a⟩ := shape hx yes
    have inc : d.core ⊆ d.active := fun _ e => List.mem_append.mpr (.inl e)
    have o : d.O ⊆ d.active := fun _ e => List.mem_append.mpr (.inr e)
    have mid : d.middle ⊆ d.active := by
      intro i hi
      rcases List.mem_append.mp hi with z | t
      · exact inc (List.mem_append.mpr (.inr z))
      exact o t
    exact a.certify ⟨fun _ e => inc (a.route.core e),fun _ => inc,
      fun _ _ => mid,fun _ _ => o⟩ hx yes (fun _ _ => rfl) hy h
  intro x y hx hy h
  exact Bool.eq_iff_iff.mpr ⟨one x y hx hy h,one y x hy hx (fun i u => (h i u).symm)⟩

theorem last_list (x : Row m) (found : P ⊆ q) (nd : q.Nodup) (high : q ⊆ d.H)
    (len : q.length ≤ d.s + d.Z.length) (fast : d.Primary P → q.length ≤ d.s) :
    ∃ u : List (Fin m), q.length + u.length ≤ d.depth ∧ ReadEnough d P (q ++ u) x := by
  have inc (u : List (Fin m)) : P ⊆ q ++ u :=
    fun _ h => List.mem_append.mpr (.inl (found h))
  by_cases paid : (P.map x).sum = d.S
  · have sub : q ⊆ d.core := fun _ h => List.mem_append.mpr (.inl (high h))
    obtain ⟨u,_,mem,size,_⟩ := complement d.ndC nd sub
    refine ⟨u,?_,inc _,?_,fun h => False.elim (h paid),fun h => False.elim (h paid)⟩
    · rw [d.lenC] at size
      have := d.lenO
      unfold depth
      omega
    · intro _ i hi
      by_cases h : i ∈ q
      · exact List.mem_append.mpr (.inl h)
      exact List.mem_append.mpr (.inr ((mem i).mpr ⟨hi,h⟩))
  by_cases main : d.Primary P
  · refine ⟨d.middle,?_,inc _,fun h => False.elim (paid h),
      fun _ _ _ h => List.mem_append.mpr (.inr h),fun _ h => False.elim (h main)⟩
    rw [middle,List.length_append,depth]
    have := fast main
    omega
  exact ⟨d.O,by unfold depth; omega,inc _,fun h => False.elim (paid h),
    fun _ h => False.elim (main h),fun _ _ _ h => List.mem_append.mpr (.inr h)⟩

theorem tree_upper {t : Tree m} (scan : d.Scans t) :
    AdaptiveAtMost d.c d.R d.vote d.depth := by
  apply complete_scan t
  intro x hx yes
  obtain ⟨P,j,a⟩ := shape (d := d) hx yes
  obtain ⟨sub,nd,high,len,fast⟩ := scan P a.route x a.support
  obtain ⟨u,size,seen⟩ := last_list x sub nd high len fast
  refine ⟨u,size,?_⟩
  intro y z hy hz good agree same
  exact a.certify seen hy good (fun i h => agree i (sub h)) hz same

#print axioms Shape.shared
#print axioms Shape.certify
#print axioms fixed_upper
#print axioms last_list
#print axioms tree_upper

end Transfers.OrderedGap.Board
