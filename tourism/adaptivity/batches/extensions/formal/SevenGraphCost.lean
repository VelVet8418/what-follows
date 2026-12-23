import SevenBoundary
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R : Nat} {c : Row 7} {V : Int} {i j k l m : Col} {M : List Col}

theorem Edge.change (e : Edge c V i j) (hk : k ∈ core) (ik : i ≠ k) (eq : c k = c j) :
    Edge c V i k :=
  ⟨e.left,hk,ik,by rw [eq]; exact e.lo,by rw [eq]; exact e.hi⟩

theorem Wide.bottom (g : Wide c R V) (hm : m ∈ core) (sm : c m=c 5+1) : c m = c 4 := by
  have := g.desc m 4 ((by decide : ∀ m : Col, m ∈ core → m ≤ 4) m hm)
  have := g.drop (i:=4) (by decide)
  have := g.cap
  omega

theorem CoversThird.flip (h : CoversThird c V M i j) : CoversThird c V M j i := by
  obtain ⟨B,size,f,s,third⟩ := h
  exact ⟨B,size,f,s,fun r hr sm one => third r hr sm (by omega)⟩

theorem Wide.adjacent_cost (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (rev : layout (slots i j k m l 5 6))
    (a : Edge c V i j) (b : Edge c V i k) (hl : l ∈ core) (hm : m ∈ core)
    (nl : ¬Edge c V i l) (nm : ¬Edge c V i m) : CoversThird c V [l,m] i j := by
  by_cases u : One c V i j
  · by_cases q : 2 ≤ c 6
    · refine ⟨[5,6],Nat.le_refl _,by simp,fun _ => by simp,?_⟩
      intro r hr sm _
      simp at hr
      rcases hr with h|h <;> subst r
      · exact False.elim (g.no_extra lay q a b sm u)
      exact False.elim (g.no_extra rev q a b sm u)
    by_cases sl : c l=c 5+1
    · refine ⟨[5,l],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
      intro r hr sm _
      simp at hr
      rcases hr with h|h <;> subst r
      · simp
      exact False.elim (g.no_dual lay a b hl hm sl sm u nl nm)
    refine ⟨[5,m],Nat.le_refl _,by simp,fun h => False.elim (q h),?_⟩
    intro r hr sm _
    simp at hr
    rcases hr with h|h <;> subst r
    · exact False.elim (sl sm)
    simp
  exact ⟨[5,6],Nat.le_refl _,by simp,fun _ => by simp,
    fun _ _ _ one => False.elim (u one)⟩

theorem Wide.triple_cost (g : Wide c R V) (p : Partition [i,j,k] [l,m])
    (lay : layout (slots i j k l m 5 6))
    (rev : layout (slots i j k m l 5 6))
    (swap : layout (slots j i k l m 5 6))
    (both : layout (slots j i k m l 5 6))
    (closed : ∀ a b, Edge c V a b → a ∈ [i,j,k] → b ∈ [i,j,k])
    (iso : Edge c V l m → (4 : Col) ∈ [i,j,k])
    (a : Edge c V i j)
    (h : Edge c V i k ∨ Edge c V j k ∨ i=4 ∨ j=4 ∨ Edge c V l m) :
    CoversThird c V [l,m] i j := by
  have hl := p.m (by simp : l ∈ [l,m])
  have hm := p.m (by simp : m ∈ [l,m])
  have qi : i ∈ [i,j,k] := by simp
  have qj : j ∈ [i,j,k] := by simp
  have miss (x y) (qx : x ∈ [i,j,k]) (my : y ∈ [l,m]) : ¬Edge c V x y :=
    fun e => p.apart _ my (closed _ _ e qx)
  rcases h with ei|ej|other
  · exact g.adjacent_cost lay rev a ei hl hm (miss _ _ qi (by simp)) (miss _ _ qi (by simp))
  · exact (g.adjacent_cost swap both a.symm ej hl hm
      (miss _ _ qj (by simp)) (miss _ _ qj (by simp))).flip
  refine ⟨[5,6],Nat.le_refl _,by simp,fun _ => by simp,?_⟩
  intro r hr sm _
  have eq := g.bottom (p.m hr) sm
  have ir : i ≠ r := fun h => p.apart _ hr (h ▸ qi)
  have jr : j ≠ r := fun h => p.apart _ hr (h ▸ qj)
  rcases other with hi|hj|e
  · exact False.elim (miss _ _ qj hr (a.symm.change (p.m hr) jr (by rw [hi,eq])))
  · exact False.elim (miss _ _ qi hr (a.change (p.m hr) ir (by rw [hj,eq])))
  have four := iso e
  have l4 : l ≠ 4 := fun h => p.apart _ (by simp : l ∈ [l,m]) (h ▸ four)
  have m4 : m ≠ 4 := fun h => p.apart _ (by simp : m ∈ [l,m]) (h ▸ four)
  simp at hr
  rcases hr with h|h <;> subst r
  · exact False.elim (miss _ _ four (by simp : m ∈ [l,m])
      (e.symm.change (by decide) m4 eq.symm).symm)
  exact False.elim (miss _ _ four (by simp : l ∈ [l,m])
    (e.change (by decide) l4 eq.symm).symm)

theorem Wide.end_mark (g : Wide c R V) (lay : layout (slots j i k l m 5 6))
    (alt : layout (slots i j l k m 5 6)) (a : Edge c V i j)
    (b : Edge c V j k) (d : Edge c V k l) (sm : c m=c 5+1)
    (u : One c V i j) : False := by
  have nd : [j,i,k,l,m,5,6].Nodup := lay
  simp at nd
  have il := nd.2.1.2.1
  by_cases v : One c V j k
  · exact g.no_fan lay a.symm b sm (by unfold One at u ⊢; omega) v
  unfold One at u v
  have := b.lo
  have := b.hi
  have := d.lo
  have := d.hi
  have := g.cap
  have := g.room.2 rfl
  have edge := g.edge a.left d.right il (by omega) (by omega)
  have := edge.hi
  exact g.no_fan alt a edge sm u (by unfold One; omega)

#print axioms Wide.triple_cost
#print axioms Wide.end_mark
end Transfers.SevenTight
