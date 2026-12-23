import SixTight
import StrictActive
namespace Transfers.Six.Strict
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l : Nat} {c x y : Row m} {r j A a b d : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}

structure Frame (r j A a b d : Fin m) : Prop where
  size : m=6
  nd : [r,j,A,a,b,d].Nodup

theorem Frame.cover (h : Frame r j A a b d) (i : Fin m) :
    i=r ∨ i=j ∨ i=A ∨ i=a ∨ i=b ∨ i=d := by
  have mem : i ∈ [r,j,A,a,b,d] := by
    apply Classical.byContradiction; intro no
    have nd := List.nodup_cons.mpr ⟨no,h.nd⟩
    have len := List.Nodup.length_le_of_subset nd (l₂ := List.finRange m) (fun l _ => List.mem_finRange l)
    simp [h.size] at len
  simpa using mem

theorem Frame.sum (h : Frame r j A a b d) (x : Row m) :
    total x=x r+x j+x A+x a+x b+x d := by
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_finRange m) h.nd).mpr
    (fun i => ⟨fun _ => by simpa using h.cover i,fun _ => List.mem_finRange i⟩)
  unfold total
  rw [(perm.map x).sum_nat]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Frame.abSwap (h : Frame r j A a b d) : Frame r j A b a d := by
  have nd := h.nd
  refine ⟨h.size,?_⟩
  simp at nd ⊢
  omega

theorem Frame.bcSwap (h : Frame r j A a b d) : Frame r j A a d b := by
  have nd := h.nd
  refine ⟨h.size,?_⟩
  simp at nd ⊢
  omega

theorem Frame.above (h : Frame r j A a b d) (x : Row m) (slack : (L : Int)+U+1=total x) :
    Low L (x r) (x j) (x A) (x a) (x b) (x d) → AboveN x 3 U := by
  rw [h.sum] at slack
  have nd := h.nd
  simp at nd
  intro yes
  unfold Low at yes
  rcases yes with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · exact triple (i := a) (a := b) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := A) (a := b) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := A) (a := a) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := A) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := b) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := a) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := A) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := A) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := j) (a := A) (b := a) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := b) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := a) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := A) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := A) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := A) (b := a) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := j) (b := d) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := j) (b := b) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := j) (b := a) (by omega) (by omega) (by omega) (by omega)
  · exact triple (i := r) (a := j) (b := A) (by omega) (by omega) (by omega) (by omega)

theorem Frame.low (h : Frame r j A a b d) (x : Row m) (slack : (L : Int)+U+1=total x)
    (yes : AboveN x 3 U) : Low L (x r) (x j) (x A) (x a) (x b) (x d) := by
  rw [h.sum] at slack
  obtain ⟨W,nd,len,hi⟩ := yes
  match W with
  | [i,n,t] =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hi
    simp at nd
    obtain ⟨⟨in',it⟩,nt⟩ := nd
    unfold Low
    rcases h.cover i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | (rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega)
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
#print axioms Frame.low
