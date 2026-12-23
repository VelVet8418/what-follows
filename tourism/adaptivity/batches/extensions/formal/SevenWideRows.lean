import SevenProbeCases
import SevenSeparated
namespace Transfers.SevenTight
open SevenSmall SevenPattern ThirdPosition
open SevenProbe (Light)
variable {R A B C : Nat} {c : Row 7} {V : Int} {i j k : Col}

structure Edge (c : Row 7) (V : Int) (i j : Col) : Prop where
  left : i ∈ core
  right : j ∈ core
  ne : i ≠ j
  lo : V+c i+c j ≤ (mass c core : Int)
  hi : (mass c core : Int) ≤ V+c i+c j+1

theorem Edge.symm (e : Edge c V i j) : Edge c V j i :=
  ⟨e.right,e.left,e.ne.symm,by have := e.lo; omega,by have := e.hi; omega⟩

theorem Wide.drop (g : Wide c R V) (hi : i ∈ core) :
    (mass c core : Int)+c 5 < ↑R+V+c i := by
  have := g.desc i 4 ((by decide : ∀ i : Col, i ∈ core → i ≤ 4) i hi)
  have h := g.lower
  simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢
  omega

theorem Wide.edge_room (g : Wide c R V) (e : Edge c V i j) :
    3 ≤ c i ∧ 2 ≤ R-c i-1 ∧ R-c i-1 ≤ c j ∧ c i+3 ≤ R := by
  have := g.drop e.left
  have := g.drop e.right
  have := g.cap
  have := g.room.2 rfl
  have := e.lo
  have := e.hi
  omega

theorem Edge.disjoint (e : Edge c V i j) :
    ∃ W : List Col, W.Nodup ∧ W.length = 3 ∧ i ∉ W ∧ j ∉ W ∧ W ⊆ core ∧
      V ≤ (↑(W.map c).sum : Int) := by
  let W := (core.erase i).erase j
  have nc : core.Nodup := by decide
  have mem := nc.mem_erase_iff.mpr (And.intro e.ne.symm e.right)
  have nw : W.Nodup := (nc.erase i).erase j
  have len : W.length = 3 := by
    unfold W
    rw [List.length_erase_of_mem mem,List.length_erase_of_mem e.left]; rfl
  have wi : i ∉ W := fun h => nc.not_mem_erase (((nc.erase i).mem_erase_iff.mp h).2)
  refine ⟨W,nw,len,wi,(nc.erase i).not_mem_erase,fun _ h =>
    List.mem_of_mem_erase (List.mem_of_mem_erase h),?_⟩
  have slack := e.lo
  unfold mass at slack
  rw [Batch.list_mass c e.left,Batch.list_mass c mem] at slack
  unfold W
  omega

theorem Edge.probe (e : Edge c V i j) (nd : [i,j,k].Nodup)
    (a : 2 ≤ A ∧ A ≤ c i) (b : 2 ≤ B ∧ B ≤ c j) (d : 1 ≤ C ∧ C ≤ c k)
    (sum : A+B+C = R) (skip : k ∉ core ∨
      (c k = c 5+1 ∧ (mass c core : Int) = V+c i+c j+1)) :
    Light c R V i j k A B C := by
  obtain ⟨W,nw,len,wi,wj,sub,high⟩ := e.disjoint
  have witness : ∃ U : List Col, U.Nodup ∧ U.length = 3 ∧ i ∉ U ∧ j ∉ U ∧ k ∉ U ∧
      V ≤ (↑(U.map c).sum : Int) := by
    by_cases wk : k ∈ W
    · obtain ⟨small,tight⟩ := skip.resolve_left (fun h => h (sub wk))
      have hk := sub wk
      have five : (5 : Col) ∉ core := by decide
      have miss : (5 : Col) ∉ W.erase k := fun h => five (sub (List.mem_of_mem_erase h))
      have free (r) (hr : r ∈ core) (no : r ∉ W.erase k) : r ∉ 5 :: W.erase k := by
        simp [no,show r ≠ 5 from fun h => five (h ▸ hr)]
      refine ⟨5 :: W.erase k,List.nodup_cons.mpr ⟨miss,nw.erase k⟩,by
        rw [List.length_cons,List.length_erase_of_mem wk,len],free i e.left
          (fun h => wi (List.mem_of_mem_erase h)),free j e.right
          (fun h => wj (List.mem_of_mem_erase h)),free k hk nw.not_mem_erase,?_⟩
      have all : (i :: j :: W).Nodup := by simp [e.ne,wi,wj,nw]
      have back := Gap.reverse_sub all (List.cons_subset.mpr ⟨e.left,List.cons_subset.mpr
        ⟨e.right,sub⟩⟩) (by rw [List.length_cons,List.length_cons,len]; decide)
      have lb := Gap.mass_sub (by decide : core.Nodup) back c
      rw [Batch.list_mass c wk] at high
      unfold mass at tight
      simp only [List.map_cons,List.sum_cons] at lb ⊢
      rw [Batch.list_mass c wk] at lb
      omega
    exact ⟨W,nw,len,wi,wj,wk,high⟩
  obtain ⟨U,nu,lu,ui,uj,uk,lower⟩ := witness
  obtain ⟨hx,test⟩ := viable (v:=V-1-C) nd (by simp : k ∈ [k]) a.2 b.2 d.2 sum nu lu ui uj
    (by omega)
  let x := triple i j A B C k
  have distinct := nd
  simp at distinct
  obtain ⟨⟨ij,ik⟩,jk⟩ := distinct
  have xi : x i = A := by simp [x,triple]
  have xj : x j = B := by simp [x,triple,Ne.symm ij]
  have xk : x k = C := by simp [x,triple,Ne.symm ik,Ne.symm jk]
  have yes : label c R V x = true := by
    apply voteN_true.mpr
    refine ⟨(voteN_true.mp test).1,U,nu,lu,?_⟩
    have eq : U.map (other c x) = U.map c := by
      apply List.map_congr_left
      intro t ht
      have ti : t ≠ i := fun h => ui (h ▸ ht)
      have tj : t ≠ j := fun h => uj (h ▸ ht)
      have tk : t ≠ k := fun h => uk (h ▸ ht)
      simp [x,other,triple,ti,tj,tk]
    rw [eq]
    omega
  refine ⟨x,⟨hx,yes,nd,rfl,?_,?_⟩,by omega,by omega,xi,xj,xk⟩
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl <;> omega
  intro t ht
  simp at ht
  simp [x,triple,ht.1,ht.2.1,ht.2.2]

#print axioms Edge.probe
end Transfers.SevenTight
