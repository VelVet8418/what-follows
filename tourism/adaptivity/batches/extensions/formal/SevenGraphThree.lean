import SevenGraphCost
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R : Nat} {c : Row 7} {V : Int} {i j k l m : Col}

theorem Wide.triple_plan (g : Wide c R V) (p : Partition [i,j,k] [l,m])
    (lay : layout (slots i j k l m 5 6))
    (nil : ¬Edge c V i l) (nim : ¬Edge c V i m)
    (njl : ¬Edge c V j l) (njm : ¬Edge c V j m)
    (nkl : ¬Edge c V k l) (nkm : ¬Edge c V k m)
    (iso : Edge c V l m → (4 : Col) ∈ [i,j,k])
    (hij : Edge c V i j → Edge c V i k ∨ Edge c V j k ∨ i=4 ∨ j=4 ∨ Edge c V l m)
    (hik : Edge c V i k → Edge c V i j ∨ Edge c V k j ∨ i=4 ∨ k=4 ∨ Edge c V l m)
    (hjk : Edge c V j k → Edge c V j i ∨ Edge c V k i ∨ j=4 ∨ k=4 ∨ Edge c V l m) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have closed : ∀ a b, Edge c V a b → a ∈ [i,j,k] → b ∈ [i,j,k] := by
    intro x y e hx
    rcases p.cover y e.right with h|h
    · exact h
    simp at hx h
    rcases hx with hi|hj|hk <;> subst x
    · rcases h with hl|hm <;> subst y
      · exact False.elim (nil e)
      exact False.elim (nim e)
    · rcases h with hl|hm <;> subst y
      · exact False.elim (njl e)
      exact False.elim (njm e)
    · rcases h with hl|hm <;> subst y
      · exact False.elim (nkl e)
      exact False.elim (nkm e)
  apply g.plan p closed
  · intro x y e nx
    have ny : y ∉ [i,j,k] := fun h => nx (closed _ _ e.symm h)
    have hx := (p.cover x e.left).resolve_left nx
    have hy := (p.cover y e.right).resolve_left ny
    simp at hx hy
    rcases hx with h|h <;> subst x <;> rcases hy with h|h <;> subst y
    · exact False.elim (e.ne rfl)
    · exact ⟨l,m,rfl,e,iso e⟩
    · exact ⟨l,m,rfl,e.symm,iso e.symm⟩
    exact False.elim (e.ne rfl)
  have fij (e : Edge c V i j) : CoversThird c V [l,m] i j := by
    apply g.triple_cost p
      lay
      (show layout (slots i j k m l 5 6) from (show [i,j,k,m,l,5,6].Nodup by simp; grind))
      (show layout (slots j i k l m 5 6) from (show [j,i,k,l,m,5,6].Nodup by simp; grind))
      (show layout (slots j i k m l 5 6) from (show [j,i,k,m,l,5,6].Nodup by simp; grind))
      closed iso e (hij e)
  have fik (e : Edge c V i k) : CoversThird c V [l,m] i k := by
    have same (r : Col) : r ∈ [i,k,j] ↔ r ∈ [i,j,k] := by simp; grind
    have part : Partition [i,k,j] [l,m] :=
      ⟨fun _ h => p.q ((same _).mp h),p.m,fun r h => (p.cover r h).imp_left (same r).mpr,
        fun _ h v => p.apart _ h ((same _).mp v),p.count,p.size⟩
    apply g.triple_cost part
      (show layout (slots i k j l m 5 6) from (show [i,k,j,l,m,5,6].Nodup by simp; grind))
      (show layout (slots i k j m l 5 6) from (show [i,k,j,m,l,5,6].Nodup by simp; grind))
      (show layout (slots k i j l m 5 6) from (show [k,i,j,l,m,5,6].Nodup by simp; grind))
      (show layout (slots k i j m l 5 6) from (show [k,i,j,m,l,5,6].Nodup by simp; grind))
      (fun a b h ha => (same b).mpr (closed a b h ((same a).mp ha)))
      (fun h => (same _).mpr (iso h)) e (hik e)
  have fjk (e : Edge c V j k) : CoversThird c V [l,m] j k := by
    have same (r : Col) : r ∈ [j,k,i] ↔ r ∈ [i,j,k] := by simp; grind
    have part : Partition [j,k,i] [l,m] :=
      ⟨fun _ h => p.q ((same _).mp h),p.m,fun r h => (p.cover r h).imp_left (same r).mpr,
        fun _ h v => p.apart _ h ((same _).mp v),p.count,p.size⟩
    apply g.triple_cost part
      (show layout (slots j k i l m 5 6) from (show [j,k,i,l,m,5,6].Nodup by simp; grind))
      (show layout (slots j k i m l 5 6) from (show [j,k,i,m,l,5,6].Nodup by simp; grind))
      (show layout (slots k j i l m 5 6) from (show [k,j,i,l,m,5,6].Nodup by simp; grind))
      (show layout (slots k j i m l 5 6) from (show [k,j,i,m,l,5,6].Nodup by simp; grind))
      (fun a b h ha => (same b).mpr (closed a b h ((same a).mp ha)))
      (fun h => (same _).mpr (iso h)) e (hjk e)
  intro x y e hx hy
  simp at hx hy
  rcases hx with hi|hj|hk <;> subst x <;> rcases hy with hi|hj|hk <;> subst y
  · exact False.elim (e.ne rfl)
  · exact fij e
  · exact fik e
  · exact (fij e.symm).flip
  · exact False.elim (e.ne rfl)
  · exact fjk e
  · exact (fik e.symm).flip
  · exact (fjk e.symm).flip
  · exact False.elim (e.ne rfl)

end Transfers.SevenTight
