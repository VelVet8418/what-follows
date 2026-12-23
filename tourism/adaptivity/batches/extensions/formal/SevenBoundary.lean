import SevenWidePlan
import SevenExtra
import SevenSpecialBlock
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R : Nat} {c : Row 7} {V : Int} {i j k l m : Col}

def One (c : Row 7) (V : Int) (i j : Col) := (mass c core : Int) = V+c i+c j+1

theorem Wide.far (g : Wide c R V) (e : Edge c V i j)
    (hk : k ∈ core) (ik : i ≠ k) (smaller : c k ≤ c j) (miss : ¬ Edge c V i k) :
    c i+c k+c 5 < R := by
  have := e.lo
  exact Nat.lt_of_not_ge (fun fit => miss (g.edge e.left hk ik fit (by omega)))

theorem Wide.special (g : Wide c R V) (e : Edge c V i j) (zero : ¬One c V i j)
    (hk : k ∉ core) :
    SevenSpecial.Light c R V i j k (c i) (R-c i-1) 1 := by
  have := g.edge_room e
  have ik : i ≠ k := fun h => hk (h ▸ e.left)
  have jk : j ≠ k := fun h => hk (h ▸ e.right)
  obtain ⟨x,pass,a,b,xi,xj,xk⟩ := e.probe (R:=R) (A:=c i) (B:=R-c i-1) (C:=1) (k:=k)
    (by simp [e.ne,ik,jk]) (by omega) (by omega) ⟨by decide,g.pos _⟩ (by omega) (.inl hk)
  refine ⟨x,pass,a,b,?_,xi,xj,xk⟩
  intro q hq t sol hole miss
  apply Decidable.byContradiction
  intro hidden
  have off := pass.off q hole
  simp at hole
  obtain ⟨y,hy,tr⟩ := Batch.move_unit pass.feasible (Ne.symm hole.2.2)
    (by omega : 0 < x k) (by have := g.pos q; omega : x q < c q)
  have out := ThirdPosition.unchanged (Batch.transfer_agree tr hidden miss)
  rw [sol x pass.feasible,sol y hy,pass.yes] at out
  have := tr.off i ik (Ne.symm hole.1)
  have := tr.off j jk (Ne.symm hole.2.1)
  have := tr.gain
  have := e.hi
  have := g.room.2 rfl
  unfold One at zero
  exact zero (g.third e hy out.symm hq (Ne.symm hole.1) (Ne.symm hole.2.1)
    (by omega) (by omega) (by omega)).2

theorem Wide.no_fan (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (a : Edge c V i j) (b : Edge c V i k) (small : c m=c 5+1)
    (u : One c V i j) (v : One c V i k) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have := g.room.2 rfl
  have big : 2 ≤ c m := by omega
  exact SevenProbe.splitFan_bad lay g.pos g.tree
    (g.heavy a big (.inr ⟨small,u,nd.1.2.2.2.1,nd.2.1.2.2.1⟩)) (g.five a) (g.unit a)
    (g.heavy b big (.inr ⟨small,v,nd.1.2.2.2.1,nd.2.2.1.2.1⟩)) (g.five b) (g.unit b)

theorem Wide.no_dual (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (a : Edge c V i j) (b : Edge c V i k) (hl : l ∈ core) (hm : m ∈ core)
    (sl : c l=c 5+1) (sm : c m=c 5+1) (u : One c V i j)
    (nl : ¬Edge c V i l) (nm : ¬Edge c V i m) : False := by
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have il := nd.1.2.2.1
  have im := nd.1.2.2.2.1
  have ik := b.ne
  have kl := nd.2.2.1.1
  have km := nd.2.2.1.2.1
  have := g.room.2 rfl
  have := g.drop b.right
  have := g.cap
  have := b.hi
  have d := g.full (i:=i) (j:=k) (k:=l) (by simp [ik,il,kl]) a.left hl
    (g.far b hl il (by omega) nl) (by omega)
  have e := g.full (i:=i) (j:=k) (k:=m) (by simp [ik,im,km]) a.left hm
    (g.far b hm im (by omega) nm) (by omega)
  rw [show c m=c l by omega] at e
  exact SevenProbe.dualFan_bad lay g.pos g.tree
    (g.heavy a (by omega : 2 ≤ c l) (.inr ⟨sl,u,il,nd.2.1.2.1⟩))
    (g.heavy a (by omega : 2 ≤ c m) (.inr ⟨sm,u,im,nd.2.1.2.2.1⟩))
    (g.five a) (g.five b) d e

theorem Wide.no_center (g : Wide c R V) (lay : layout (slots i j k l m 5 6))
    (a : Edge c V i j) (b : Edge c V i k) (d : Edge c V j l) (hm : m ∈ core)
    (sm : c m=c 5+1) (u : One c V i j) (ni : ¬Edge c V i m) (nl : ¬Edge c V l m) :
    False := by
  by_cases v : One c V i k
  · exact g.no_fan lay a b sm u v
  have nd : [i,j,k,l,m,5,6].Nodup := lay
  simp at nd
  have im := nd.1.2.2.2.1
  have jm := nd.2.1.2.2.1
  have km := nd.2.2.1.2.1
  have lm := nd.2.2.2.1.1
  have := g.room.2 rfl
  have := g.drop b.right
  have := g.drop a.right
  have := g.cap
  have := b.hi
  have := d.hi
  have both := g.full (i:=i) (j:=k) (k:=m) (by simp [b.ne,im,km]) a.left hm
    (g.far b hm im (by omega) ni) (by omega)
  have other' := g.full (i:=l) (j:=j) (k:=m) (by simp [d.ne.symm,lm,jm]) d.right hm
    (g.far d.symm hm lm (by omega) nl) (by omega)
  have inside : ∀ q ∈ [0,1,2,3,4], slots i j k l m 5 6 q ∈ core := by
    intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · exact a.left
    · exact a.right
    · exact b.right
    · exact d.right
    exact hm
  unfold One at u
  have := g.drop hm
  have eq : R-c j-1=c i := by omega
  have heavy := g.heavy a.symm (by omega : 2 ≤ c m) (.inr ⟨sm,by omega,jm,im⟩)
  have five := g.five a.symm
  rw [eq] at heavy five
  exact SevenSpecial.corner_bad lay g.pos g.tree inside other' (g.five d) both
    (g.special b v (by decide)) (g.special b v (by decide)) heavy five

#print axioms Wide.no_center
#print axioms Wide.no_dual
end Transfers.SevenTight
