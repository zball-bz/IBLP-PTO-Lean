import Carry.Keep
namespace OneY.PairPTO.Window.Relax.Budget
open Price (old liftPrice)
open Neighbour (rect splitPoint before crossed seam samePrice lift_le)
variable {B b d n c u x y a p l q j t w : ℕ} {M P : Price}

theorem old_read_cap (cu : c<u) (t1 : t≤B+1) (h : S B a+t<p) :
    S B (old c u a)+t<liftPrice (S B c) (S B u) p := by
  rw [←move_S cu t1]
  exact (Price.liftPrice_succ _ _ _).symm.trans_le (Price.liftPrice_mono h)

namespace Parallel
variable (s : Parallel B b d n c u l w M P)
include s

theorem simple (ax : a≤x) (xy : x≤y) (yn : y<n) (anc : M a x=a+1) (t1 : t≤1)
    (p : a+t<M x y) : S B a+tile d t<P (S B x) (S B y) := by
  have h := s.h.read ax xy yn anc t1 p
  have := tile_mono s.db t;omega

theorem readOld (ax : a≤old c u x) (xy : x≤y) (yn : y<n)
    (anc : Price.copy M c u l a (old c u x)=a+1) (t1 : t≤1)
    (p : a+t<Price.copy M c u l (old c u x) (old c u y)) :
    S B a+tile d t<Price.copy P (S B c) (S B u) w (S B (old c u x)) (S B (old c u y)) := by
  have xn := xy.trans_lt yn
  rw [s.small.copy_old s.cu xy yn] at p
  rw [←SP B s.cu,←SP B s.cu,s.large.copy_old (SL.mpr s.cu) (SE.mpr xy) (SL.mpr yn)]
  rcases splitPoint s.cu s.un (ax.trans_lt (Price.old_lt xn)) with ⟨ca,au⟩|⟨z,_,rfl⟩
  · have cx : c≤x := by unfold old at ax;split at ax <;> omega
    rw [seam s.cu ca au cx] at anc
    have ec : c<M c x := crossed ca (u:=u) (by omega)
    have fc : M c x=c+1 := le_antisymm (s.small.bound_le cx xn) ec
    have o : c<M x y := crossed ca (u:=u) (by omega)
    have z : S B c<P (S B x) (S B y) := s.h.read cx xy yn fc (Nat.zero_le 1) o
    exact (room (s.db.trans s.bal) au t).trans (strong z)
  have zx := Neighbour.before ax
  rw [s.small.copy_old s.cu zx xn,samePrice s.cu] at anc
  exact old_read_cap s.cu (tile_le (s.db.trans s.bal) t) (s.simple zx xy yn anc t1 (lift_le t1 p))

theorem readAcross (ax : a≤x) (cx : c≤x) (xu : x<u) (cy : c≤y) (yn : y<n)
    (anc : Price.copy M c u l a x=a+1) (t1 : t≤1)
    (p : a+t<Price.copy M c u l x (old c u y)) :
    S B a+tile d t<Price.copy P (S B c) (S B u) w (S B x) (S B (old c u y)) := by
  rw [Price.copy_internal xu] at anc
  rw [seam s.cu cx xu cy] at p
  rw [←Nat.add_zero (S B x),seamLarge s.cu cx xu cy (Nat.zero_le _),Nat.add_zero]
  have br := s.simple ax xu.le s.un anc t1 (by omega)
  have av := room (s.db.trans s.bal) (ax.trans_lt xu) t
  by_cases g : c≤a
  · have bc : c<M c y := crossed g (u:=u) (by omega)
    have fc : M c y=c+1 := le_antisymm (s.small.bound_le cy yn) bc
    have m : S B c<P (S B c) (S B y) :=
      s.h.pair cy yn fc (Nat.zero_le _) (SE.mpr cy)
    rw [s.higher (by omega)]
    exact lt_min (lt_min av br) (av.trans (strong m))
  have ac : a<c := by omega
  have x0 := s.small.same_le ax xu.le s.un
  have m := s.small.same_le ac.le s.cu.le s.un
  have k0 := s.cap
  have a0 := s.small.bound ac (s.cu.trans s.un)
  have hc : M a c=a+1 := by omega
  have p' : a+t<M c y := by unfold liftPrice at p;split at p <;> omega
  exact lt_min (lt_min (s.gate ac.le hc t1 (by omega)) br)
    (weak _ _ (s.simple ac.le cy yn hc t1 p'))

theorem next : Follows B d (n+(u-c)) (Price.copy M c u l)
    (Price.copy P (S B c) (S B u) w) := by
  refine ⟨s.pin,s.pos,s.pair,?_⟩
  intro a x y t ax xy yn anc t1 p
  rcases rect xy s.cu s.un yn with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal (xy.trans_lt yu)] at anc
    rw [Price.copy_internal (SL.mpr yu)]
    rw [Price.copy_internal yu] at p
    exact s.simple ax xy (yu.trans s.un) anc t1 p
  · exact s.readOld ax ij jn anc t1 p
  exact s.readAcross ax cx xu cj jn anc t1 p

end Parallel
#print axioms Parallel.next
end OneY.PairPTO.Window.Relax.Budget
