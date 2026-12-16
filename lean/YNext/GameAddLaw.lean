import YNext.GameAdd

/-! The inherited arithmetic and marker constraints after an
extension. Only the edge to the newly visible vertex is new. -/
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


namespace Extend
variable (q : Extend s d U) (a : Lawful m s)
include q a

theorem old_node (h : listed s i) : PointOK m d i := by
  have t := q.step.node a.stem h
  rw [PointOK,q.keep _ h,←t.slot h,←t.start h]
  exact a.node _ h

theorem old_edge (h : edge B.A (sheet s) i j) : LineOK m d i j := by
  rw [LineOK,q.keep _ h.left,q.keep _ h.right,←(q.step.node a.stem h.right).start h.right]
  exact a.edge _ _ h

theorem old_link (h : listed s i) (z : hot B.A (sheet d) i)
    (v : hot B.A (sheet s) (tip B.A (sheet s)) →
      (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))).digit≤U.digit) :
    LinkOK m d i := by
  have b := q.step.node a.stem h
  have z₀ := (b.hot h).mpr z
  have t := a.route.link _ h z₀
  have u := a.link _ h z₀
  have p := (zero_bound _ _).trans_lt t.pLt
  have e₀ := q.step.early.e p (a.stem.below h)
  have p₀ := q.step.early.p p (a.stem.below h)
  constructor
  · rw [e₀,←(q.step.node a.stem t.source.right).start t.source.right];exact u.cont
  · rw [e₀,q.keep _ t.source.right,q.keep _ h];exact u.early
  · rw [p₀,q.keep _ t.source.left,q.keep _ h];exact u.band
  · rw [p₀,q.keep _ t.source.left,q.keep _ h];exact u.slot
  · rw [p₀,q.keep _ t.source.left,q.keep _ h];exact u.red
  intro j e
  rw [←b.rho h z₀,q.keep _ (t.dest a.route).1]
  rcases q.step.split a.stem e with l|⟨rfl,rfl⟩
  · rw [q.keep _ l.right];exact u.child _ l
  rw [q.placed];exact v z₀

theorem install (h : Live B.A (sheet d)) (c : Normalize B.A (sheet d))
    (t : Tone U (slot B.A (sheet d) (nxt B.A (sheet s))))
    (e : ¬start B.A (sheet d) (nxt B.A (sheet s)))
    (w : Adj (stamp m s (tip B.A (sheet s))) U)
    (v : hot B.A (sheet s) (tip B.A (sheet s)) →
      (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))).digit≤U.digit)
    (l : hot B.A (sheet d) (nxt B.A (sheet s)) → LinkOK m d (nxt B.A (sheet s))) :
    Added s d U := by
  refine ⟨q,q.framed,h,c,?_,?_,?_⟩
  · intro i n
    rcases q.step.marked _ n with x|rfl
    · exact q.old_node a x
    rw [PointOK,q.placed]
    have b := (zero_bound _ _).trans_lt q.step.last.lt
    exact ⟨t,fun r => (b.ne' (r.resolve_right e)).elim⟩
  · intro i j g
    rcases q.step.split a.stem g with x|⟨rfl,rfl⟩
    · exact q.old_edge a x
    rw [LineOK,q.placed,q.keep _ a.stem.top]
    exact ⟨fun t => (e t).elim,fun _ => w⟩
  intro i n z
  rcases q.step.marked _ n with x|rfl
  · exact q.old_link a x z v
  exact l z

end Extend

theorem Lawful.silent (a : Lawful m s) (h : Silent B.A (sheet s) i)
    (t : Tone U (slot B.A i (nxt B.A (sheet s))))
    (e : ¬start B.A i (nxt B.A (sheet s)))
    (w : Adj (stamp m s (tip B.A (sheet s))) U)
    (v : hot B.A (sheet s) (tip B.A (sheet s)) →
      (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))).digit≤U.digit) :
    ∃ d, sheet d=i ∧ Added s d U := by
  obtain ⟨d,b,q⟩ := a.extend h.tack h.ready U
  refine ⟨d,b,q.install a ?_ ?_ ?_ ?_ w v ?_⟩
  · rw [b];exact h.ready
  · rw [b];exact h.norm
  · rw [b];exact t
  · rw [b];exact e
  intro z
  rw [b] at z;exact (h.idle z).elim

#print axioms Lawful.silent
end
end YNext.Inside.Language
