import YNext.GameAttach

/-! Real-cell transport, including the new cells of a long
interval. A displaced digit is a proper predecessor of the old
cut, so the boundary exchange fixes it. -/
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


theorem Got.interior (q : Got T R s k g f) (v : Lawful m s)
    (h : listed s i) (e : 0< i) (u : ¬start B.A (sheet s) i) (c : slot B.A (sheet s) i=0)
    (p : 0<j) (l : j≤midLen B.A k (sheet s) (sheet f) i) :
    let W := stamp m f (part B.A k (sheet s) (sheet f) i j)
    W.owner=(stamp m s i).owner ∧ W.band=(stamp m s i).band ∧
      W.digit<(stamp m s i).digit ∧ W.slot=0 := by
  have y := v.stem.parent _ h e
  have z := q.receipt.arc h e
  have a := z.strict q.result.1.stem p (l.trans (add_right_more _ _ _))
  rw [at_zero] at a
  have t := (v.edge _ _ y).2 u
  have m₀ := (v.tone y.right).zero.mpr c
  have b := q.result.1.middle (q.receipt.icon y.left).marked (q.receipt.icon h).marked
    (z.marked (j:=j) (l.trans (add_right_more _ _ _))) a (z.atLt q.result.1.stem l)
    (by rw [q.moved _ y.left,q.moved _ h];exact t) (by rw [q.moved _ h];exact m₀)
  rw [q.moved _ h] at b
  exact b

theorem Mirrors.lifted (p : Mirrors U V W) (a : U.owner=brim B)
    (c : V.owner=δ.val) (v : V.digit<δ.val) : W=(rise δ).shiftTime V :=
  Moment.equal (p.1.trans (a.trans (lift_owner c).symm)) p.2.1
    (p.2.2.1.trans (lift_below c v).symm) p.2.2.2

namespace Aligned
variable (x : Aligned δ m s r) (a : Lawful m s) (q : Got T R s k g f)
    (p : Scan B.A (sheet s) r k (sheet f))
include x a q p

theorem column {u v w : B.N} (t : Cell B.A r u v w)
    (e : j≤midLen B.A k (sheet s) (sheet f) v) :
    stamp m f (φ B.A k w+j)=placeAt δ m f (part B.A k (sheet s) (sheet f) v j) := by
  have y := x.work.arrows _ _ _ t
  have b := x.work.twin _ _ _ t
  rcases (zero_bound B.A j).eq_or_lt with l|l
  · rw [←l,add_zero,Arith.Moves.part,at_zero,y.qeq,placeAt,q.moved _ b.marked,q.moved _ y.left]
    exact x.cells _ _ _ t
  obtain ⟨c,d,h⟩ := p.wide t (fun f => l.not_ge (e.trans_eq f))
  have z := (x.work.red _ _ _ t c).2
  have u₀ := (q.old h).ray z d l e
  have v₀ := cell_data _ _ _ _ _ _ x.work.form t
  have w₀ := x.inherits a y.left v₀.1 (y.lt.le.trans v₀.2.2.1)
  have w₁ := x.inherits a y.right (v₀.1.trans y.lt.le) v₀.2.2.1
  have n := x.work.shutL _ y.right (v₀.1.trans_lt y.lt) v₀.2.2.1
  have o := q.interior a y.right ((zero_bound _ _).trans_lt y.lt) n c l e
  exact u₀.lifted (by rw [x.cells _ _ _ t];exact lift_owner w₀)
    (o.1.trans w₁) ((o.2.2.1.trans_le (Moment.below _)).trans_eq w₁)

theorem scan : Aligned δ m f (baseRow B.A k (sheet s)) := by
  have e := (p.fixed (zero_bound B.A _)).1
  change minPt B.A (baseRow B.A k (sheet s))=_ at e
  refine ⟨p.top,?_,?_,?_⟩
  · rw [e];exact (q.receipt.icon x.work.first).start.mpr x.origin
  · rw [e,q.moved _ x.work.first];exact x.owner
  intro i j z c
  obtain ⟨u,v,w,b,t,l,rfl,rfl,rfl⟩ := p.decode c
  exact x.column a q p t l

omit x a in
theorem fixed_pay :
    placeAt δ m f (pivot B.A (baseRow B.A k (sheet s)))=placeAt δ m s (pivot B.A r) := by
  rw [placeAt,p.piv,q.moved _ p.work.cut];rfl

end Aligned

#print axioms Aligned.column
#print axioms Aligned.scan
end
end YNext.Inside.Language
