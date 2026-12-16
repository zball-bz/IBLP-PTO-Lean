import Carry.Neighbour
namespace OneY.PairPTO.Window.Relax.Neighbour
open Price (old liftPrice)
variable {r H n m c u k i x y a p l q j t w : ℕ} {D E : Scores} {M P : Price}

theorem Track.pay (h : Track r n D E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (f : Near r D k p c) :
    ∃ q, q<E k (S c) (S u) ∧ Legal r E k q (S c) ∧
       (k=r → q=p) ∧ (k<r → 2*p≤q) := by
  rcases kr.eq_or_lt with e|e
  · subst k
    exact ⟨p,v.trans_le (h.last cu.le un),.inl rfl,fun _ => rfl,by omega⟩
  have a := h.bands e
  have cn := cu.trans un
  have hi : S c<S n := S_lt.mpr cn
  have b := v.trans_le (h.src.1 kr cu.le un)
  rcases (f.resolve_left e.ne) with l|⟨x,t,xc,par,t1,rfl⟩
  · subst p
    have z := a.pin cn
    have g := h.tgt.1 kr (Nat.zero_le _) hi
    exact ⟨0,a.pos cu.le un v,.inr ⟨by omega,by omega⟩,by omega,by omega⟩
  have m : S x+t≤S c := by unfold S;omega
  have z := a.pair xc cn par t1 m
  have g := h.tgt.1 kr m hi
  exact ⟨_,a.read xc cu.le un par t1 v,.inr ⟨m,by omega⟩,by omega,by unfold S;omega⟩

structure Parallel (n c u l w : ℕ) (M P : Price) : Prop where
  h : Follows n M P
  small : Price.Valid M n
  large : Price.Valid P (S n)
  cu : c<u
  un : u<n
  cap : min l (c+1) ≤ M c u
  enough : 2*l≤w
  higher : c<l → 2*l<w

theorem Parallel.large_cut (a : Parallel n c u l w M P) : S c<S u := S_lt.mpr a.cu

theorem S_room (a : x<n) : S x<S n := S_lt.mpr a

theorem splitPoint (cu : c<u) (un : u<n) (yn : y<n+(u-c)) :
    (c≤y ∧ y<u) ∨ ∃ z, z<n ∧ y=old c u z := by
  by_cases yc : y<c
  · exact Or.inr ⟨y,by omega,(Price.old_of_lt yc).symm⟩
  by_cases yu : y<u
  · exact Or.inl ⟨by omega,yu⟩
  exact Or.inr ⟨y-(u-c),by omega,by unfold old;split <;> omega⟩

theorem past (cu : c<u) (ge : u≤old c u x) : c≤x := by
  unfold old at ge;split at ge <;> omega

theorem before {d e : ℕ} (l : old c u d≤old c u e) : d≤e :=
  Nat.le_of_not_gt fun g => l.not_gt (Price.old_strict g)

theorem rect (xy : x≤y) (cu : c<u) (un : u<n) (yn : y<n+(u-c)) :
    y<u ∨
    (∃ a b, x=old c u a ∧ y=old c u b ∧ a≤b ∧ b<n) ∨
    (∃ b, y=old c u b ∧ c≤x ∧ x<u ∧ c≤b ∧ b<n) := by
  by_cases yu : y<u
  · exact .inl yu
  obtain ⟨b,bn,yb⟩ := (splitPoint cu un yn).resolve_left (by omega)
  rcases splitPoint cu un (xy.trans_lt yn) with ⟨a,l⟩|⟨z,_,e⟩
  · right;right;exact ⟨_,yb,a,l,past cu (by omega),bn⟩
  exact Or.inr (Or.inl ⟨_,_,e,yb,before (c:=c) (u:=u) (by omega),bn⟩)

theorem seam (cu : c<u) (cx : c≤x) (xu : x<u) (cy : c≤y) :
    Price.copy M c u l x (old c u y)=
       min (min l (M x u)) (liftPrice c u (M c y)) := by
  rw [Price.old_of_ge cy,Price.copy,if_neg (by omega),if_neg (by omega),if_pos xu,
    Nat.add_sub_cancel,Price.seam]

theorem seamLarge (cu : c<u) (cx : c≤x) (xu : x<u) (cy : c≤y) (t1 : t≤1) :
    Price.copy P (S c) (S u) w (S x+t) (S (old c u y))=
       min (min w (P (S x+t) (S u))) (liftPrice (S c) (S u) (P (S c) (S y))) := by
  rw [← SP cu,seam (S_lt.mpr cu) (by unfold S;omega) (by unfold S;omega) (S_le.mpr cy)]

theorem samePrice (cu : c<u) : liftPrice c u p=old c u x+1 ↔ p=x+1 := by
  unfold liftPrice old;split_ifs <;> omega

theorem lift_le (t1 : t≤1)
    (w : old c u a + t < liftPrice c u p) :
    a+t<p := by
  unfold old liftPrice at w;split_ifs at w <;> omega

theorem crossed (c0 : c≤a) (w : a<liftPrice c u p) : c<p := by
  unfold liftPrice at w;split at w <;> omega

#print axioms Track.pay
end OneY.PairPTO.Window.Relax.Neighbour
