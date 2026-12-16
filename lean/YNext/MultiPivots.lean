import YNext.MultiAligned

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


theorem lift_owner (e : U.owner=δ.val) : ((rise δ).shiftTime U).owner=brim B := by
  rw [Exchange.own,e];exact (rise δ).move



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
  have b := rise_ready (a.valid x.work.cut) (x.pivot_owner a).le
  have y := rise_ready (a.valid e.left) ((Moment.owner_le (a.advance e).le).trans (x.pivot_owner a).le)
  exact y.adjacent b ((a.edge _ _ e).2 (x.work.shutL _ e.right x.work.form.lt le_rfl))


theorem pending (v : hot B.A (sheet s) (tip B.A (sheet s))) :
    Bound (stamp m s (tip B.A (sheet s)))
      (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))) (placeAt δ m s (pivot B.A r)) := by
  rw [x.work.dest v]
  exact .inr ⟨(x.adjacent a).1,Ahead.of_le le_rfl⟩

theorem allows : Allows (placeAt δ m s (pivot B.A r)).owner (placeAt δ m s (pivot B.A r)).digit :=
  (rise_ready (a.valid x.work.cut) (x.pivot_owner a).le).allow (a.valid x.work.cut)

theorem new_link (c : ¬start B.A (sheet s) (center B.A r))
    (b : Extend s d (placeAt δ m s (pivot B.A r)))
    (q : Exit B.A (sheet s) r (sheet d))
    (_g : hot B.A (sheet d) (nxt B.A (sheet s))) :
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
    rfl
  intro i u
  exact (u.lt.not_ge (q.tack.limit a.stem u.right)).elim

end Aligned

#print axioms Aligned.new_link

namespace Aligned
variable (x : Aligned δ m s r) (a : Lawful m s)
include x a

theorem attach (c : ¬start B.A (sheet s) (center B.A r)) :
    ∃ d, sheet d=shortStep B.A (sheet s) r ∧ Added s d (placeAt δ m s (pivot B.A r)) := by
  have y := x.lift a c
  obtain ⟨d,e,q⟩ := a.extend y.writes.tack y.attached (placeAt δ m s (pivot B.A r))
  have b : Exit B.A (sheet s) r (sheet d) := by rw [e];exact y.writes
  refine ⟨d,e,q.install a (by rw [e];exact y.attached) b.stamp.norm ?_ b.cont
    (x.adjacent a) (x.allows a) (x.pending a) (x.new_link a c q b)⟩
  rw [b.slot_eq]
  exact a.tone x.work.cut

theorem next (b : Added s d (placeAt δ m s (pivot B.A r)))
    (g : NextRow B.A r i (nxt B.A (sheet s))) (t : Work B.A (sheet d) i) :
    Aligned δ m d i := by
  refine ⟨t,?_,?_,?_⟩
  · rw [g.left];exact ((b.step.node a.stem x.work.first).start x.work.first).mp x.origin
  · rw [g.left,b.keep _ x.work.first];exact x.owner
  intro u v w q
  rcases (g.cells _ _ _).mp q with p|⟨rfl,rfl,rfl⟩
  · rw [b.keep _ (x.work.twin _ _ _ p).marked,b.keep _ (x.work.arrows _ _ _ p).left]
    exact x.cells _ _ _ p
  rw [b.placed,b.keep _ x.work.cut];rfl

theorem center_lt (c : ¬start B.A (sheet s) (center B.A r)) :
    placeAt δ m s (pivot B.A r)<placeAt δ m s (center B.A r) :=
  ((rise_ready (a.valid x.work.cut) (x.pivot_owner a).le).lt (rise_ok.mpr (x.center_owner a c).le)).mpr
    (a.advance x.work.central)

end Aligned

#print axioms Aligned.attach
#print axioms Aligned.next
end
end YNext.Inside.Language.Multi
