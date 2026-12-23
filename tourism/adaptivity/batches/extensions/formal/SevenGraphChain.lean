import SevenGraphCost
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R : Nat} {c : Row 7} {V : Int} {i j k l m : Col}

theorem Wide.chain_plan (g : Wide c R V) (p : Partition [i,j,k,l] [m])
    (lay : layout (slots i j k l m 5 6))
    (nim : ¬Edge c V i m)
    (njm : ¬Edge c V j m)
    (nkm : ¬Edge c V k m)
    (nlm : ¬Edge c V l m)
    (a : Edge c V i j) (b : Edge c V j k) (d : Edge c V k l) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have closed : ∀ a b, Edge c V a b → a ∈ [i,j,k,l] → b ∈ [i,j,k,l] := by
    intro x y e hx
    rcases p.cover y e.right with h|h
    · exact h
    simp at hx h
    rcases hx with hi|hj|hk|hl <;> subst x
    · subst y; exact False.elim (nim e)
    · subst y; exact False.elim (njm e)
    · subst y; exact False.elim (nkm e)
    · subst y; exact False.elim (nlm e)
  apply g.plan p closed
  · intro x y e nx
    have ny : y ∉ [i,j,k,l] := fun h => nx (closed _ _ e.symm h)
    have hx := (p.cover x e.left).resolve_left nx
    have hy := (p.cover y e.right).resolve_left ny
    simp at hx hy
    subst x; subst y; exact False.elim (e.ne rfl)
  have q : ¬2 ≤ c 6 := fun h => g.no_path lay h a b d
  have hm := p.m (by simp : m ∈ [m])
  have fij (e : Edge c V i j) : CoversThird c V [m] i j := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.end_mark (show layout (slots j i k l m 5 6) from (show [j,i,k,l,m,5,6].Nodup by simp; grind)) (show layout (slots i j l k m 5 6) from (show [i,j,l,k,m,5,6].Nodup by simp; grind)) e b d sm one
  have fik (e : Edge c V i k) : CoversThird c V [m] i k := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.no_star (show layout (slots k i j l m 5 6) from (show [k,i,j,l,m,5,6].Nodup by simp; grind)) e.symm b.symm d
  have fil (e : Edge c V i l) : CoversThird c V [m] i l := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.no_center (show layout (slots i l j k m 5 6) from (show [i,l,j,k,m,5,6].Nodup by simp; grind)) e a d.symm hm sm one nim nkm
  have fjk (e : Edge c V j k) : CoversThird c V [m] j k := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.no_center (show layout (slots j k i l m 5 6) from (show [j,k,i,l,m,5,6].Nodup by simp; grind)) e a.symm d hm sm one njm nlm
  have fjl (e : Edge c V j l) : CoversThird c V [m] j l := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.no_star (show layout (slots j i k l m 5 6) from (show [j,i,k,l,m,5,6].Nodup by simp; grind)) a.symm b e
  have fkl (e : Edge c V k l) : CoversThird c V [m] k l := by
    refine ⟨[5],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm one
    simp at hr
    subst r
    apply False.elim
    exact g.end_mark (show layout (slots k l j i m 5 6) from (show [k,l,j,i,m,5,6].Nodup by simp; grind)) (show layout (slots l k i j m 5 6) from (show [l,k,i,j,m,5,6].Nodup by simp; grind)) e.symm b.symm a.symm sm (by unfold One; omega)
  intro x y e hx hy
  simp at hx hy
  rcases hx with hi|hj|hk|hl <;> subst x <;> rcases hy with hi|hj|hk|hl <;> subst y
  · exact False.elim (e.ne rfl)
  · exact fij e
  · exact fik e
  · exact fil e
  · exact (fij e.symm).flip
  · exact False.elim (e.ne rfl)
  · exact fjk e
  · exact fjl e
  · exact (fik e.symm).flip
  · exact (fjk e.symm).flip
  · exact False.elim (e.ne rfl)
  · exact fkl e
  · exact (fil e.symm).flip
  · exact (fjl e.symm).flip
  · exact (fkl e.symm).flip
  · exact False.elim (e.ne rfl)

end Transfers.SevenTight
