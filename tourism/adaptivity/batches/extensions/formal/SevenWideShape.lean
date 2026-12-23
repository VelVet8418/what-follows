import SevenWideRows
namespace Transfers.SevenTight
open SevenSmall SevenPattern
open SevenProbe (Light)
variable {R A B C : Nat} {c : Row 7} {V : Int} {i j k l m : Col}

theorem Wide.heavy (g : Wide c R V) (e : Edge c V i j)
    (hk : 2 ≤ c k) (skip : k ∉ core ∨
      (c k = c 5+1 ∧ (mass c core : Int) = V+c i+c j+1 ∧ i ≠ k ∧ j ≠ k)) :
    Strong c R V i j k (c i-1) (R-c i-1) 2 := by
  have nd : [i,j,k].Nodup := by
    rcases skip with miss|⟨_,_,a,b⟩
    · simp [e.ne,show i ≠ k from fun h => miss (h ▸ e.left),
        show j ≠ k from fun h => miss (h ▸ e.right)]
    simp [e.ne,a,b]
  have := g.edge_room e
  obtain ⟨x,pass,a,b,u,v,w⟩ := e.probe (R:=R) (A:=c i-1) (B:=R-c i-1) (C:=2)
    nd (by omega) (by omega) (by omega) (by omega) (skip.imp_right fun h => ⟨h.1,h.2.1⟩)
  refine ⟨x,pass,?_,u,v,w⟩
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl <;> omega

theorem Wide.five (g : Wide c R V) (e : Edge c V i j) :
    Strong c R V i j 5 (c i-1) (R-c i-1) 2 :=
  g.heavy e (g.room.2 rfl) (.inl (by decide))

theorem Wide.six (g : Wide c R V) (q : 2 ≤ c 6) (e : Edge c V i j) :
    Strong c R V i j 6 (c i-1) (R-c i-1) 2 :=
  g.heavy e q (.inl (by decide))

theorem Wide.unit (g : Wide c R V) (e : Edge c V i j) :
    Light c R V i j 6 (c i) (R-c i-1) 1 := by
  have := g.edge_room e
  have nd := (by decide : ∀ i j : Col, i ∈ core → j ∈ core → i ≠ j → [i,j,6].Nodup)
    i j e.left e.right e.ne
  exact e.probe nd (by omega) (by omega) ⟨by decide,g.pos _⟩ (by omega) (.inl (by decide))

theorem Wide.no_star (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (a : Edge c V i j) (b : Edge c V i k) (d : Edge c V i l) : False :=
  SevenProbe.star_bad lay g.pos g.tree (g.five a) (g.unit a)
    (g.five b) (g.unit b) (g.five d) (g.unit d)

theorem Wide.no_path (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (q : 2 ≤ c 6) (a : Edge c V i j) (b : Edge c V j k) (d : Edge c V k l) : False :=
  SevenProbe.path_bad lay g.pos g.tree (g.five a.symm) (g.six q a.symm)
    (g.five b) (g.six q b) (g.five b.symm) (g.six q b.symm) (g.five d) (g.six q d)

theorem Wide.no_extra (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (q : 2 ≤ c 6) (a : Edge c V i j) (b : Edge c V i k)
    (small : c l = c 5+1) (one : (mass c core : Int) = V+c i+c j+1) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have := g.room.2 rfl
  exact SevenProbe.extra_bad lay g.pos g.tree (g.five a) (g.six q a)
    (g.five b) (g.six q b) (g.heavy a (by omega : 2 ≤ c l)
      (.inr ⟨small,one,nd.1.2.2.1,nd.2.1.2.1⟩))

theorem Wide.full (g : Wide c R V) (nd : [i,j,k].Nodup)
    (hi : i ∈ core) (hk : k ∈ core) (big : c i+c k+c 5 < R)
    (fits : R ≤ c i+c j+c k) :
    Strong c R V i j k (c i) (R-c i-c k) (c k) := by
  have ik : i ≠ k := by simp at nd; exact nd.1.2
  have ci := (core_leading g.toOrdered).hi i hi
  have ck := (core_leading g.toOrdered).hi k hk
  have room := g.room
  have := g.cap
  exact strong_row nd (by omega) (by omega) (by omega) (by omega) hi hk ik (.inl rfl) (by omega)

theorem Wide.no_cross (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (far : c i+c j+c 5 < R)
    (a : Edge c V i k) (b : Edge c V i l) (d : Edge c V j m) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have ij := nd.1.1
  have ik := nd.1.2.1
  have il := nd.1.2.2.1
  have im := nd.1.2.2.2.1
  have kj := Ne.symm nd.2.1.1
  have lj := Ne.symm nd.2.1.2.1
  have mj := Ne.symm nd.2.1.2.2.1
  have := g.cap
  have := a.hi
  have := b.hi
  have := d.hi
  have := g.pos i
  have := g.pos j
  exact SevenProbe.cross_bad lay g.pos g.tree
    (g.full (i:=i) (j:=k) (k:=j) (by simp [ik,ij,kj]) a.left d.left far (by omega))
    (g.full (i:=i) (j:=l) (k:=j) (by simp [il,ij,lj]) a.left d.left far (by omega))
    (g.full (i:=i) (j:=m) (k:=j) (by simp [im,ij,mj]) a.left d.left far (by omega))
    (g.unit a) (g.unit b) (g.unit d)

#print axioms Wide.no_star
#print axioms Wide.no_path
#print axioms Wide.no_cross
#print axioms Wide.no_extra
end Transfers.SevenTight
