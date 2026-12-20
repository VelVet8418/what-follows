import TriBlind

/-!
# A play on the enlarged pool with one reserved zero
-/

namespace Transfers.Triple.Spare

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

variable (o : Spare c z t M j a b T S q)
include o

theorem price (perm : (g :: f :: i :: Q).Perm (j :: M))
    (hist : Choice M a b (T ++ S ++ [q,t]) (provisional z j a b q) Q r) :
    ∃ w d, Agree Q w r ∧ (Deal c z t M j a b T (i :: Q) g f w d ∨
      Deal c z t M j a b T (i :: Q) f g w d) := by
  by_cases paid : a ∈ i :: Q ∨ b ∈ i :: Q
  · have clean := (o.locate perm).1
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp clean
    obtain ⟨w,game,same⟩ := o.opt.step nd hist i fresh
    by_cases jpaid : j ∈ i :: Q
    · exact ⟨_,_,same.symm,.inl (o.seen_donor perm game paid jpaid)⟩
    have place : j = g ∨ j = f := by simpa [jpaid] using perm.mem_iff.mpr List.mem_cons_self
    rcases place with rfl | rfl
    · exact ⟨_,_,same.symm,.inr (o.hidden_donor
        ((List.Perm.swap _ _ _).trans perm) game paid)⟩
    · exact ⟨_,_,same.symm,.inl (o.hidden_donor perm game paid)⟩
  obtain ⟨w,same,ok⟩ := o.blind perm hist paid
  exact ⟨_,_,same,.inl ok⟩

theorem play {G : Row m → Row m → Prop}
    (done : ∀ {Q g f w d}, Deal c z t M j a b T Q g f w d →
      ∃ x y, G x y ∧ ∀ k, k ≠ g → k ≠ f → x k = w k ∧ y k = w k) :
    Plays (j :: M) z G := by
  obtain ⟨init,first⟩ := o.start
  apply play_last o.opt.step first _ o.nd (by rw [List.length_cons,o.count];omega)
  intro Q r _ hist i g f loc
  have perm : (g :: f :: i :: Q).Perm (j :: M) := (List.perm_middle (l₁ := [g,f])).trans loc
  obtain ⟨w,d,same,choice⟩ := o.price perm hist
  obtain ⟨x,y,ends,fixed,off⟩ : ∃ x y, G x y ∧
      (∀ k, k ≠ g → k ≠ f → x k = w k ∧ y k = w k) ∧
      ∀ k, k ∉ j :: M → w k = z k := by
    rcases choice with yes | yes
    · obtain ⟨x,y,h,eq⟩ := done yes
      exact ⟨x,y,h,eq,yes.off⟩
    · obtain ⟨x,y,h,eq⟩ := done yes
      exact ⟨x,y,h,fun k kg kf => eq k kf kg,yes.off⟩
  obtain ⟨_,_,_,mg,mf,_,gin,fin⟩ := o.locate perm
  have given (k) (hk : k ∈ i :: Q) : x k = w k ∧ y k = w k :=
    fixed k (fun e => mg (e ▸ hk)) (fun e => mf (e ▸ hk))
  have eq := given i List.mem_cons_self
  exact ⟨x,y,ends,fun k hk => (given k (List.mem_cons_of_mem _ hk)).1.trans (same k hk),
    fun k hk => (given k (List.mem_cons_of_mem _ hk)).2.trans (same k hk),
    eq.1.trans eq.2.symm,fun k hk => by
      rw [← off k hk]
      exact fixed k (fun e => hk (e ▸ gin)) (fun e => hk (e ▸ fin))⟩

#print axioms play

end Transfers.Triple.Spare
