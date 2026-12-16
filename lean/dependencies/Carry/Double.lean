import Carry.Bridge

/-! In particular, the second member of a full ancestor remains full.
At a new full seam the charge was on a strictly higher band. -/
namespace OneY.PairPTO.Window.Relax.Neighbour
open Price (old liftPrice)
variable {n c u x y a p l q j t w : ℕ} {M P : Price}

namespace Parallel
variable (s : Parallel n c u l w M P)
include s

theorem pin {x} (b : x<n+(u-c)) : 0 < Price.copy P (S c) (S u) w 0 (S x) := by
  by_cases h : x<u
  · rw [Price.copy_internal (S_lt.mpr h)];exact s.h.pin (h.trans s.un)
  obtain ⟨y,e,rfl⟩ := (splitPoint s.cu s.un b).resolve_left (by omega)
  rw [← SP s.cu]
  have a := s.large.preserve (cap:=w) s.large_cut (show 0≤S y by omega)
    (S_room e) (p:=0) (s.h.pin e)
  rw [Price.old_of_lt (show 0<S c by unfold S;omega)] at a
  exact a

theorem pos (xy : x≤y) (b : y<n+(u-c)) (h : 0<Price.copy M c u l x y) :
    0<Price.copy P (S c) (S u) w (S x) (S y) := by
  rcases rect xy s.cu s.un b with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal yu] at h
    rw [Price.copy_internal (S_lt.mpr yu)]
    exact s.h.pos xy (yu.trans s.un) h
  · rw [s.small.copy_old s.cu ij jn] at h
    rw [←SP s.cu,←SP s.cu,s.large.copy_old s.large_cut (S_le.mpr ij) (S_room jn)]
    have a := s.h.pos ij jn (lift_pos h)
    unfold liftPrice;split <;> omega
  rw [seam s.cu cx xu cj] at h
  rw [←Nat.add_zero (S x),seamLarge s.cu cx xu cj (Nat.zero_le 1)]
  have a := s.h.pos xu.le s.un (by omega)
  have d := s.h.pos cj jn (lift_pos (c:=c) (u:=u) (by omega))
  have h0 := s.enough
  simp only [Nat.add_zero]
  unfold liftPrice;split <;> omega

theorem pair (xy : x≤y) (b : y<n+(u-c)) (h : Price.copy M c u l x y=x+1)
    (t1 : t≤1) (b' : S x+t≤S y) :
    S x+t < Price.copy P (S c) (S u) w (S x+t) (S y) := by
  rcases rect xy s.cu s.un b with yu|⟨i,j,rfl,rfl,ij,jn⟩|⟨j,rfl,cx,xu,cj,jn⟩
  · rw [Price.copy_internal yu] at h
    rw [Price.copy_internal (S_lt.mpr yu)]
    exact s.h.pair xy (yu.trans s.un) h t1 b'
  · rw [s.small.copy_old s.cu ij jn,samePrice s.cu] at h
    have z : S i+t≤S j := by
      rcases ij.eq_or_lt with e|e
      · subst i;omega
      unfold S;omega
    rw [←S_old s.cu t1,←SP s.cu]
    exact s.large.preserve s.large_cut z (S_room jn) (s.h.pair ij jn h t1 z)
  rw [seam s.cu cx xu cj] at h
  rw [seamLarge s.cu cx xu cj t1]
  have d := s.small.bound xu s.un
  have a := s.h.pair xu.le s.un (by omega) t1 (show S x+t≤S u by unfold S;omega)
  have r : c<M c j := crossed cx (u:=u) (by omega)
  have e := s.small.bound_le cj jn
  have f := s.h.pair cj jn (by omega) (Nat.zero_le 1) (S_le.mpr cj)
  simp only [Nat.add_zero] at f
  have hw := s.higher (by omega)
  unfold liftPrice S at *
  split_ifs <;> omega

end Parallel
#print axioms Parallel.pair
end OneY.PairPTO.Window.Relax.Neighbour
