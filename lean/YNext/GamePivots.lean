import YNext.GameAligned

/-! The emitted tag is uniquely prescribed by the pivot. On a
red outgoing centre the old lower bound is fixed by the lift. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}


theorem lift_owner (e : U.owner=δ.val) : ((rise δ).shiftTime U).owner=brim B := by
  rw [Exchange.own,e];exact (rise δ).move

theorem lift_below (e : U.owner=δ.val) (h : U.digit<δ.val) :
    ((rise δ).shiftTime U).digit=U.digit :=
  (rise_ready.mpr e.le).digit.trans (Exchange.fixed (E:=rise δ) h)

theorem lift_above (e : U.owner=δ.val) : U.digit≤((rise δ).shiftTime U).digit := by
  rcases U.below.lt_or_eq with p|p
  · rw [lift_below e (p.trans_eq e)]
  rw [(rise_ready.mpr e.le).digit,p,e]
  exact δ.property.2.le.trans_eq (rise δ).move.symm

namespace Aligned
variable (x : Aligned δ m s r) (a : Lawful m s)
include x a

theorem lift (c : ¬start B.A (sheet s) (center B.A r)) : Liftable B.A (sheet s) r :=
  ⟨x.work,a.live,x.head_start,c⟩

theorem adjacent :
    Adj (stamp m s (tip B.A (sheet s))) (placeAt δ m s (pivot B.A r)) := by
  have f := x.work.form.last
  have e := x.work.arrows _ _ _ f
  have u := x.cells _ _ _ f
  rw [x.work.parent] at u
  rw [u]
  have b := rise_ready.mpr (x.pivot_owner a).le
  have y := rise_ready.mpr ((Moment.owner_le (a.advance e).le).trans (x.pivot_owner a).le)
  exact y.adjacent b ((a.edge _ _ e).2 (x.work.shutL _ e.right x.work.form.lt le_rfl))

theorem pending (v : hot B.A (sheet s) (tip B.A (sheet s))) :
    (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))).digit≤
    (placeAt δ m s (pivot B.A r)).digit := by
  rw [x.work.dest v]
  exact lift_above (x.pivot_owner a)

theorem red_old (p : ¬start B.A (sheet s) (center B.A r))
    (c : slot B.A (sheet s) (center B.A r)=0) (z : (stamp m s (pivot B.A r)).slot=0) :
    (placeAt δ m s (pivot B.A r)).digit=(stamp m s (pivot B.A r)).digit := by
  have u := ((a.edge _ _ x.work.central).2 p).zero z
  have l := (a.tone x.work.central.right).zero.mpr c
  have w := u.2.2.resolve_right fun h => by have := h.1.symm.trans l;contradiction
  exact lift_below (x.pivot_owner a) ((w.2.trans_le (Moment.below _)).trans_eq (x.center_owner a p))

theorem new_link (c : ¬start B.A (sheet s) (center B.A r))
    (b : Extend s d (placeAt δ m s (pivot B.A r)))
    (q : Exit B.A (sheet s) r (sheet d))
    (g : hot B.A (sheet d) (nxt B.A (sheet s))) :
    LinkOK m d (nxt B.A (sheet s)) := by
  have y := q.content x.work.form.1
  have l : e B.A (sheet d) (nxt B.A (sheet s))=center B.A r := congrArg _ y
  have h : p B.A (sheet d) (nxt B.A (sheet s))=pivot B.A r := congrArg _ y
  have v := x.work.central
  constructor
  · rw [l,←(q.tack.node a.stem v.right).start v.right];exact c
  · rw [l,b.keep _ v.right,b.placed,x.center_owner a c,placeAt,lift_owner (x.pivot_owner a)]
    exact δ.property.2
  · rw [h,b.keep _ v.left,b.placed];rfl
  · rw [h,b.keep _ v.left,b.placed];rfl
  · rw [b.placed,h,b.keep _ v.left]
    exact fun z => (x.red_old a c (q.burns.mp g) z).le
  intro i u
  exact (u.lt.not_ge (q.tack.limit a.stem u.right)).elim

end Aligned

#print axioms Aligned.new_link
end
end YNext.Inside.Language
