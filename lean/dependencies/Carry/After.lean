import Carry.Double

/-!
The extra unit is charged at the immediate predecessor only.
If two old points are separated by an insertion, lifting prices
preserves precisely the one available successor test.
-/
namespace OneY.PairPTO.Window.Relax.Neighbour
open Price (old liftPrice)
variable {n c u x y a p l q j t w : ℕ} {M P : Price}

theorem high_read (cu : c<u) (au : a<u) (t1 : t≤1) (s : S c<p) :
    S a+t < liftPrice (S c) (S u) p := by
  unfold liftPrice;rw [if_neg s.not_ge]
  unfold S at *;omega

theorem old_read_cap (cu : c<u) (t1 : t≤1) (h : S a+t<p) :
    S (old c u a)+t<liftPrice (S c) (S u) p := by
  rw [←S_old cu t1]
  exact (Price.liftPrice_succ _ _ _).symm.trans_le (Price.liftPrice_mono h)

namespace Parallel
variable (s : Parallel n c u l w M P)
include s

theorem readOld (ax : a≤old c u x) (xy : x≤y) (yn : y<n)
    (anc : Price.copy M c u l a (old c u x)=a+1) (t1 : t≤1)
    (p : a+t<Price.copy M c u l (old c u x) (old c u y)) :
    S a+t<Price.copy P (S c) (S u) w (S (old c u x)) (S (old c u y)) := by
  have xn := xy.trans_lt yn
  rw [s.small.copy_old s.cu xy yn] at p
  rw [←SP s.cu,←SP s.cu,s.large.copy_old s.large_cut (S_le.mpr xy) (S_room yn)]
  rcases splitPoint s.cu s.un (ax.trans_lt (Price.old_lt xn)) with ⟨ca,au⟩|⟨z,_,rfl⟩
  · have cx : c≤x := by unfold old at ax;split at ax <;> omega
    rw [seam s.cu ca au cx] at anc
    have ec : c<M c x := crossed ca (u:=u) (by omega)
    have fc : M c x=c+1 := le_antisymm (s.small.bound_le cx xn) ec
    have o : c<M x y := crossed ca (u:=u) (by omega)
    have b : S c<P (S x) (S y) := s.h.read cx xy yn fc (Nat.zero_le 1) o
    exact high_read s.cu au t1 b
  have zx := before ax
  rw [s.small.copy_old s.cu zx xn,samePrice s.cu] at anc
  exact old_read_cap s.cu t1 (s.h.read zx xy yn anc t1 (lift_le t1 p))

theorem readAcross (ax : a≤x) (cx : c≤x) (xu : x<u) (cy : c≤y) (yn : y<n)
    (anc : Price.copy M c u l a x=a+1) (t1 : t≤1)
    (p : a+t<Price.copy M c u l x (old c u y)) :
    S a+t<Price.copy P (S c) (S u) w (S x) (S (old c u y)) := by
  rw [Price.copy_internal xu] at anc
  rw [seam s.cu cx xu cy] at p
  rw [←Nat.add_zero (S x),seamLarge s.cu cx xu cy (Nat.zero_le 1),Nat.add_zero]
  have b := s.h.read ax xu.le s.un anc t1 (by omega)
  have z := s.enough
  apply lt_min
  · exact lt_min (by unfold S;omega) b
  by_cases g : c≤a
  · have bc : c<M c y := crossed g (u:=u) (by omega)
    have fc : M c y=c+1 := le_antisymm (s.small.bound_le cy yn) bc
    have m : S c<P (S c) (S y) :=
      s.h.pair cy yn fc (Nat.zero_le 1) (S_le.mpr cy)
    exact high_read s.cu (ax.trans_lt xu) t1 m
  have ac : a<c := by omega
  have x0 := s.small.same_le ax xu.le s.un
  have m := s.small.same_le ac.le s.cu.le s.un
  have k0 := s.cap
  have a0 := s.small.bound ac (s.cu.trans s.un)
  have hc : M a c=a+1 := by omega
  have p' : a+t<M c y := by unfold liftPrice at p;split at p <;> omega
  have o := s.h.read ac.le cy yn hc t1 p'
  unfold liftPrice;split <;> omega

theorem next : Follows (n+(u-c)) (Price.copy M c u l)
    (Price.copy P (S c) (S u) w) := by
  refine ⟨s.pin,s.pos,s.pair,?_⟩
  intro a x y t ax xy yn anc t1 p
  rcases rect xy s.cu s.un yn with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal (xy.trans_lt yu)] at anc
    rw [Price.copy_internal yu] at p
    rw [Price.copy_internal (S_lt.mpr yu)]
    exact s.h.read ax xy (yu.trans s.un) anc t1 p
  · exact s.readOld ax ij jn anc t1 p
  exact s.readAcross ax cx xu cj jn anc t1 p

end Parallel
#print axioms Parallel.next
end OneY.PairPTO.Window.Relax.Neighbour
