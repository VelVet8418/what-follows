import SixTight
import SevenNoUni
namespace Transfers.Seven.Strict
open Transfers.Six
open Batch
set_option maxHeartbeats 45000000
variable {m R v q L K T H X i k l N : Nat} {c x y : Row m} {r j A a b d E : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}

structure Frame (r j A a b d E : Fin m) : Prop where
  size : m=7
  nd : [r,j,A,a,b,d,E].Nodup

theorem Frame.cover (h : Frame r j A a b d E) (i : Fin m) :
    i=r ∨ i=j ∨ i=A ∨ i=a ∨ i=b ∨ i=d ∨ i=E := by
  have mem : i ∈ [r,j,A,a,b,d,E] := by
    apply Classical.byContradiction; intro no
    have nd := List.nodup_cons.mpr ⟨no,h.nd⟩
    have len := List.Nodup.length_le_of_subset nd (l₂ := List.finRange m) (fun l _ => List.mem_finRange l)
    simp [h.size] at len
  simpa using mem

theorem Frame.sum (h : Frame r j A a b d E) (x : Row m) :
    total x=x r+x j+x A+x a+x b+x d+x E := by
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_finRange m) h.nd).mpr
    (fun i => ⟨fun _ => by simpa using h.cover i,fun _ => List.mem_finRange i⟩)
  unfold total
  rw [(perm.map x).sum_nat]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Frame.abSwap (h : Frame r j A a b d E) : Frame r j A b a d E := by
  exact ⟨h.size,((List.Perm.swap b a [d,E]).cons A |>.cons j |>.cons r).nodup_iff.mp h.nd⟩

theorem Frame.bcSwap (h : Frame r j A a b d E) : Frame r j A a d b E := by
  exact ⟨h.size,((List.Perm.swap d b [E]).cons a |>.cons A |>.cons j |>.cons r).nodup_iff.mp h.nd⟩

theorem Frame.above (h : Frame r j A a b d E) (x : Row m) (slack : (L : Int)+U+1=total x) :
    Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) → AboveN x 3 U := by
  rw [h.sum] at slack
  have nd := h.nd
  simp at nd
  obtain ⟨⟨rj,rA,ra,rb,rd,rE⟩,⟨jA,ja,jb,jd,jE⟩,⟨Aa,Ab,Ad,AE⟩,⟨ab,ad,aE⟩,⟨bd,bE⟩,dE⟩ := nd
  intro yes
  unfold Low at yes
  rcases yes with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · exact triple (i := b) (a := d) (b := E) bd bE dE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := a) (a := d) (b := E) ad aE dE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := a) (a := b) (b := E) ab aE bE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := a) (a := b) (b := d) ab ad bd (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := d) (b := E) Ad AE dE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := b) (b := E) Ab AE bE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := b) (b := d) Ab Ad bd (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := a) (b := E) Aa AE aE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := a) (b := d) Aa Ad ad (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := A) (a := a) (b := b) Aa Ab ab (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := d) (b := E) jd jE dE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := b) (b := E) jb jE bE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := b) (b := d) jb jd bd (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := a) (b := E) ja jE aE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := a) (b := d) ja jd ad (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := a) (b := b) ja jb ab (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := A) (b := E) jA jE AE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := A) (b := d) jA jd Ad (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := A) (b := b) jA jb Ab (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := j) (a := A) (b := a) jA ja Aa (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := d) (b := E) rd rE dE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := b) (b := E) rb rE bE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := b) (b := d) rb rd bd (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := a) (b := E) ra rE aE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := a) (b := d) ra rd ad (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := a) (b := b) ra rb ab (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := A) (b := E) rA rE AE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := A) (b := d) rA rd Ad (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := A) (b := b) rA rb Ab (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := A) (b := a) rA ra Aa (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := j) (b := E) rj rE jE (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := j) (b := d) rj rd jd (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := j) (b := b) rj rb jb (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := j) (b := a) rj ra ja (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)
  · exact triple (i := r) (a := j) (b := A) rj rA jA (by clear h rj rA ra rb rd rE jA ja jb jd jE Aa Ab Ad AE ab ad aE bd bE dE; omega)

private theorem use0 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x b+x d+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inl (by omega))

private theorem use1 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x a+x d+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inl (by omega)))

private theorem use2 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x a+x b+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inl (by omega))))

private theorem use3 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x a+x b+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

private theorem use4 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x d+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))

private theorem use5 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x b+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))

private theorem use6 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x b+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))

private theorem use7 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x a+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))

private theorem use8 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x a+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))

private theorem use9 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x A+x a+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))

private theorem use10 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x d+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))

private theorem use11 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x b+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))

private theorem use12 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x b+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))

private theorem use13 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x a+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))

private theorem use14 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x a+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))

private theorem use15 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x a+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))

private theorem use16 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x A+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))

private theorem use17 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x A+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))

private theorem use18 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x A+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))

private theorem use19 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x j+x A+x a)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))

private theorem use20 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x d+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))

private theorem use21 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x b+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))

private theorem use22 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x b+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))

private theorem use23 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x a+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))

private theorem use24 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x a+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))

private theorem use25 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x a+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))

private theorem use26 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x A+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))

private theorem use27 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x A+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))

private theorem use28 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x A+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))

private theorem use29 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x A+x a)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))

private theorem use30 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x j+x E)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))

private theorem use31 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x j+x d)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))

private theorem use32 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x j+x b)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))

private theorem use33 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x j+x a)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))

private theorem use34 (x : Row m) (slack : (L : Int)+U+1=↑(x r+x j+x A+x a+x b+x d+x E)) (hi : U < ↑(x r+x j+x A)) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))))))))))))))))))))))

theorem Frame.low (h : Frame r j A a b d E) (x : Row m) (slack : (L : Int)+U+1=total x)
    (yes : AboveN x 3 U) : Low L (x r) (x j) (x A) (x a) (x b) (x d) (x E) := by
  rw [h.sum] at slack
  obtain ⟨W,nd,len,hi⟩ := yes
  match W with
  | [i,n,t] =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hi
    simp at nd
    obtain ⟨⟨in',it⟩,nt⟩ := nd
    rcases h.cover i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
        · exact use34 x slack (by omega)
        · exact use33 x slack (by omega)
        · exact use32 x slack (by omega)
        · exact use31 x slack (by omega)
        · exact use30 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact use34 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use29 x slack (by omega)
        · exact use28 x slack (by omega)
        · exact use27 x slack (by omega)
        · exact use26 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact use33 x slack (by omega)
        · exact use29 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use25 x slack (by omega)
        · exact use24 x slack (by omega)
        · exact use23 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact use32 x slack (by omega)
        · exact use28 x slack (by omega)
        · exact use25 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use22 x slack (by omega)
        · exact use21 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact use31 x slack (by omega)
        · exact use27 x slack (by omega)
        · exact use24 x slack (by omega)
        · exact use22 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use20 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (it rfl)
        · exact use30 x slack (by omega)
        · exact use26 x slack (by omega)
        · exact use23 x slack (by omega)
        · exact use21 x slack (by omega)
        · exact use20 x slack (by omega)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
        · exact use34 x slack (by omega)
        · exact use33 x slack (by omega)
        · exact use32 x slack (by omega)
        · exact use31 x slack (by omega)
        · exact use30 x slack (by omega)
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use34 x slack (by omega)
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
        · exact use19 x slack (by omega)
        · exact use18 x slack (by omega)
        · exact use17 x slack (by omega)
        · exact use16 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use33 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use19 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use15 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use13 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use32 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use18 x slack (by omega)
        · exact use15 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use12 x slack (by omega)
        · exact use11 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use31 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use17 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use12 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use10 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use30 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use16 x slack (by omega)
        · exact use13 x slack (by omega)
        · exact use11 x slack (by omega)
        · exact use10 x slack (by omega)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact use34 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use29 x slack (by omega)
        · exact use28 x slack (by omega)
        · exact use27 x slack (by omega)
        · exact use26 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use34 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
        · exact use19 x slack (by omega)
        · exact use18 x slack (by omega)
        · exact use17 x slack (by omega)
        · exact use16 x slack (by omega)
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use29 x slack (by omega)
        · exact use19 x slack (by omega)
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
        · exact use9 x slack (by omega)
        · exact use8 x slack (by omega)
        · exact use7 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use28 x slack (by omega)
        · exact use18 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use9 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use6 x slack (by omega)
        · exact use5 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use27 x slack (by omega)
        · exact use17 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use8 x slack (by omega)
        · exact use6 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use4 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use26 x slack (by omega)
        · exact use16 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use7 x slack (by omega)
        · exact use5 x slack (by omega)
        · exact use4 x slack (by omega)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact use33 x slack (by omega)
        · exact use29 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use25 x slack (by omega)
        · exact use24 x slack (by omega)
        · exact use23 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use33 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use19 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use15 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use13 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use29 x slack (by omega)
        · exact use19 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
        · exact use9 x slack (by omega)
        · exact use8 x slack (by omega)
        · exact use7 x slack (by omega)
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use25 x slack (by omega)
        · exact use15 x slack (by omega)
        · exact use9 x slack (by omega)
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
        · exact use3 x slack (by omega)
        · exact use2 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use24 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use8 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use3 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use1 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use23 x slack (by omega)
        · exact use13 x slack (by omega)
        · exact use7 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use2 x slack (by omega)
        · exact use1 x slack (by omega)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact use32 x slack (by omega)
        · exact use28 x slack (by omega)
        · exact use25 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use22 x slack (by omega)
        · exact use21 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use32 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use18 x slack (by omega)
        · exact use15 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use12 x slack (by omega)
        · exact use11 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use28 x slack (by omega)
        · exact use18 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use9 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use6 x slack (by omega)
        · exact use5 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use25 x slack (by omega)
        · exact use15 x slack (by omega)
        · exact use9 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
        · exact use3 x slack (by omega)
        · exact use2 x slack (by omega)
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use22 x slack (by omega)
        · exact use12 x slack (by omega)
        · exact use6 x slack (by omega)
        · exact use3 x slack (by omega)
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
        · exact use0 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use21 x slack (by omega)
        · exact use11 x slack (by omega)
        · exact use5 x slack (by omega)
        · exact use2 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use0 x slack (by omega)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact use31 x slack (by omega)
        · exact use27 x slack (by omega)
        · exact use24 x slack (by omega)
        · exact use22 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use20 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use31 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use17 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use12 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use10 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use27 x slack (by omega)
        · exact use17 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use8 x slack (by omega)
        · exact use6 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use4 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use24 x slack (by omega)
        · exact use14 x slack (by omega)
        · exact use8 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use3 x slack (by omega)
        · exact False.elim (it rfl)
        · exact use1 x slack (by omega)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use22 x slack (by omega)
        · exact use12 x slack (by omega)
        · exact use6 x slack (by omega)
        · exact use3 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
        · exact use0 x slack (by omega)
      · exact False.elim (in' rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use20 x slack (by omega)
        · exact use10 x slack (by omega)
        · exact use4 x slack (by omega)
        · exact use1 x slack (by omega)
        · exact use0 x slack (by omega)
        · exact False.elim (it rfl)
        · exact False.elim (nt rfl)
    · rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (nt rfl)
        · exact use30 x slack (by omega)
        · exact use26 x slack (by omega)
        · exact use23 x slack (by omega)
        · exact use21 x slack (by omega)
        · exact use20 x slack (by omega)
        · exact False.elim (it rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use30 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use16 x slack (by omega)
        · exact use13 x slack (by omega)
        · exact use11 x slack (by omega)
        · exact use10 x slack (by omega)
        · exact False.elim (it rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use26 x slack (by omega)
        · exact use16 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use7 x slack (by omega)
        · exact use5 x slack (by omega)
        · exact use4 x slack (by omega)
        · exact False.elim (it rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use23 x slack (by omega)
        · exact use13 x slack (by omega)
        · exact use7 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use2 x slack (by omega)
        · exact use1 x slack (by omega)
        · exact False.elim (it rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use21 x slack (by omega)
        · exact use11 x slack (by omega)
        · exact use5 x slack (by omega)
        · exact use2 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact use0 x slack (by omega)
        · exact False.elim (it rfl)
      · rcases h.cover t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact use20 x slack (by omega)
        · exact use10 x slack (by omega)
        · exact use4 x slack (by omega)
        · exact use1 x slack (by omega)
        · exact use0 x slack (by omega)
        · exact False.elim (nt rfl)
        · exact False.elim (it rfl)
      · exact False.elim (in' rfl)
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
#print axioms Frame.low
