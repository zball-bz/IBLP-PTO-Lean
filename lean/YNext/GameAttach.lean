import YNext.GamePivots

/-! Every nonfinal aligned short row can be attached. Extension
of the list of matched cells needs only one new equality. -/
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


namespace Aligned
variable (x : Aligned δ m s r) (a : Lawful m s)
include x a

theorem attach (c : ¬start B.A (sheet s) (center B.A r)) :
    ∃ d, sheet d=shortStep B.A (sheet s) r ∧ Added s d (placeAt δ m s (pivot B.A r)) := by
  have y := x.lift a c
  obtain ⟨d,e,q⟩ := a.extend y.writes.tack y.attached (placeAt δ m s (pivot B.A r))
  have b : Exit B.A (sheet s) r (sheet d) := by rw [e];exact y.writes
  refine ⟨d,e,q.install a (by rw [e];exact y.attached) b.stamp.norm ?_ b.cont
    (x.adjacent a) (x.pending a) (x.new_link a c q b)⟩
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
  ((rise_ready.mpr (x.pivot_owner a).le).lt (rise_ready.mpr (x.center_owner a c).le)).mpr
    (a.advance x.work.central)

end Aligned

#print axioms Aligned.attach
#print axioms Aligned.next
end
end YNext.Inside.Language
