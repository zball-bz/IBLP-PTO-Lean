import Carry.Spend
namespace OneY.PairPTO.Window.Relax.Budget
open Price (old liftPrice)
open Neighbour (rect splitPoint before crossed seam samePrice lift_le)
variable {B b d n c u x y a p l q j t w : ℕ} {M P : Price}

theorem seamLarge (cu : c<u) (cx : c≤x) (xu : x<u) (cy : c≤y) (t1 : t≤B+1) :
    Price.copy P (S B c) (S B u) w (S B x+t) (S B (old c u y))=
       min (min w (P (S B x+t) (S B u))) (liftPrice (S B c) (S B u) (P (S B c) (S B y))) := by
  have m := (SE (B:=B)).mpr cx
  have v := gap B xu
  rw [←SP B cu,seam (SL.mpr cu) (by omega) (by omega) (SE.mpr cy)]

theorem strong (h : S B c<p) : S B u<liftPrice (S B c) (S B u) p := by
  unfold liftPrice;split <;> omega

theorem weak (c u : ℕ) (h : d<p) : d<liftPrice c u p := by
  unfold liftPrice;split <;> omega

namespace Parallel
variable (s : Parallel B b d n c u l w M P)
include s

theorem pin (e : x<n+(u-c)) (j0 : j≤B) :
    j < Price.copy P (S B c) (S B u) w j (S B x) := by
  by_cases h : x<u
  · rw [Price.copy_internal (SL.mpr h)];exact s.h.pin (h.trans s.un) j0
  obtain ⟨y,g,rfl⟩ := (splitPoint s.cu s.un e).resolve_left (by omega)
  have jc := j0.trans_lt (below B c)
  have a := s.large.preserve (cap:=w) ((SL (B:=B)).mpr s.cu)
    (j0.trans (below B y).le) (SL.mpr g) (p:=j) (s.h.pin g j0)
  rw [Price.old_of_lt jc,SP _ s.cu] at a
  exact a

theorem pos (xy : x≤y) (e : y<n+(u-c)) (h : 0<Price.copy M c u l x y) :
    d<Price.copy P (S B c) (S B u) w (S B x) (S B y) := by
  rcases rect xy s.cu s.un e with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal yu] at h
    rw [Price.copy_internal (SL.mpr yu)]
    exact s.db.trans_lt (s.h.pos xy (yu.trans s.un) h)
  · rw [s.small.copy_old s.cu ij jn] at h
    rw [←SP B s.cu,←SP B s.cu,s.large.copy_old (SL.mpr s.cu) (SE.mpr ij) (SL.mpr jn)]
    exact weak _ _ (s.db.trans_lt (s.h.pos ij jn (lift_pos h)))
  rw [seam s.cu cx xu cj] at h
  rw [←Nat.add_zero (S B x),seamLarge s.cu cx xu cj (Nat.zero_le _),Nat.add_zero]
  exact lt_min (lt_min (s.enough (by omega)) (s.db.trans_lt (s.h.pos xu.le s.un (by omega))))
    (weak _ _ (s.db.trans_lt (s.h.pos cj jn (lift_pos (c:=c) (u:=u) (by omega)))))

theorem pair (xy : x≤y) (e : y<n+(u-c)) (h : Price.copy M c u l x y=x+1)
    (t1 : t≤B+1) (b' : S B x+t≤S B y) :
    S B x+t < Price.copy P (S B c) (S B u) w (S B x+t) (S B y) := by
  rcases rect xy s.cu s.un e with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal yu] at h
    rw [Price.copy_internal (SL.mpr yu)]
    exact s.h.pair xy (yu.trans s.un) h t1 b'
  · rw [s.small.copy_old s.cu ij jn,samePrice s.cu] at h
    have z : S B i+t≤S B j := by
      rcases ij.eq_or_lt with f|f
      · subst i;omega
      have := gap B f;omega
    rw [←move_S s.cu t1,←SP B s.cu]
    exact s.large.preserve (SL.mpr s.cu) z (SL.mpr jn) (s.h.pair ij jn h t1 z)
  rw [seam s.cu cx xu cj] at h
  rw [seamLarge s.cu cx xu cj t1]
  have a := s.small.bound xu s.un
  have b0 := gap B xu
  have x0 := s.h.pair xu.le s.un (by omega) t1 (show S B x+t≤S B u by omega)
  have r : c<M c j := crossed cx (u:=u) (by omega)
  have o := s.small.bound_le cj jn
  have f : S B c<P (S B c) (S B j) :=
    s.h.pair cj jn (by omega) (Nat.zero_le _) (SE.mpr cj)
  have hw := s.higher (by omega)
  have a0 := strong (u:=u) f
  omega

end Parallel
#print axioms Parallel.pair
end OneY.PairPTO.Window.Relax.Budget
