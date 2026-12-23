import TotalThree

/-!
# The first list for a row total of at least four

Choose the k/2+1 largest individual allowances in the core. For a
positive reply only the case of a single observed unit needs a new
estimate. An ordinary candidate for the balance can be reused in a
different passing row with two compulsory observations.
-/
namespace Transfers.ExactTotal

variable {m : Nat} {g : Game m} {d : Core g} {i j z : Fin m}
  {x : Row m} {b : Nat}

structure Cut (d : Core g) where
  I : List (Fin m)
  nd : I.Nodup
  len : I.length = g.k/2 + 1
  sub : I ⊆ d.C
  dom : ∀ i ∈ I, ∀ j ∈ d.C, j ∉ I → d.u j ≤ d.u i
  deep : g.k/2 + 2 ≤ g.D
  high : 4 ≤ g.R

theorem cut_exists (d : Core g) (deep : g.k/2 + 2 ≤ g.D) (high : 4 ≤ g.R) :
    Nonempty (Cut d) := by
  obtain ⟨I,nd,len,sub,dom⟩ := choose_top d.u d.nd (g.k/2+1) (by rw [d.len]; omega)
  exact ⟨I,nd,len,sub,dom,deep,high⟩

namespace Cut

variable (w : Cut d)

theorem fits : w.I.length ≤ g.D + g.k/2 := by
  have := w.deep
  rw [w.len]
  omega

theorem selected : ∃ i ∈ w.I, d.b ≤ d.u i := by
  by_cases seen : d.p ∈ w.I
  · exact ⟨d.p,seen,d.low_y d.point⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil w.I (List.ne_nil_of_length_pos (by rw [w.len]; omega))
  exact ⟨i,hi,Nat.le_trans (d.low_y d.point) (w.dom i hi _ d.mem seen)⟩

private theorem single (r : g.Reply w.I x i (x i) b) (one : x i = 1) : g.Finish w.I x := by
  let J := g.choices w.I i (x i) b
  have nd : J.Nodup := Game.choices_nd
  have apart (j) (hj : j ∈ J) := (Game.mem_choices.mp hj).1
  refine ⟨J,?_,r.correct (fun _ h => h)⟩
  by_cases inside : J ⊆ d.C
  · have len := disjoint_length nd w.nd apart inside w.sub
    have := d.ask_within w.deep
    omega
  obtain ⟨z,hz,out⟩ : ∃ z ∈ J, z ∉ d.C := by
    apply Classical.byContradiction
    intro none
    exact inside fun j hj => Decidable.byContradiction fun h => none ⟨j,hj,h⟩
  have big (j) (hj : j ∈ J) : b ≤ d.u j := by
    have ne : i ≠ j := fun e => apart _ hj (e ▸ r.read)
    have le := d.bound (Game.mem_choices.mp hj).2 j
    rwa [right ne] at le
  have zcap := Nat.le_trans (big _ hz) (d.cap z)
  obtain ⟨l,hl,le⟩ := w.selected
  have bl := Nat.le_trans (Nat.le_trans zcap (d.low z out)) le
  let F := l :: J.erase z
  have nf : F.Nodup := List.nodup_cons.mpr
    ⟨fun h => apart _ (List.mem_of_mem_erase h) hl,nd.erase z⟩
  have miss : z ∉ F := by
    rw [show F = l :: J.erase z from rfl,List.mem_cons,not_or]
    exact ⟨fun e => apart _ hz (e.symm ▸ hl),nd.not_mem_erase⟩
  have h := w.high
  have bal := r.sum
  have allow (j) (hj : j ∈ F) : 2 ≤ d.u j := by
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    have := big _ (List.mem_of_mem_erase hj)
    omega
  have pay := d.alone_cost nf out miss ⟨l,List.mem_cons_self⟩ (a := g.R-2)
    (by omega) (Nat.le_refl 2) (by omega) (by omega) allow
  have len : F.length = J.length := by
    rw [show F = l :: J.erase z from rfl,List.length_cons,List.length_erase_of_mem hz]
    have := List.length_pos_of_mem hz
    omega
  rw [len,ite_eq_left (by omega : 2 ≤ g.R-2)] at pay
  rw [w.len]
  omega

theorem positive (h : g.Good x) (hi : i ∈ w.I) (pos : 0 < x i) : g.Finish w.I x := by
  rcases Game.split_reply h w.fits hi pos with done | ⟨b,r⟩
  · exact done
  by_cases one : x i = 1
  · exact w.single r one
  exact r.large_first (Nat.le_of_eq w.len) (by omega)

#print axioms positive

end Cut
end Transfers.ExactTotal
