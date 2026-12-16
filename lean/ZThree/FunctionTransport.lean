import ZThree.FunctionClause

/-! A function in the small stage with domain below the critical
point is sent to the literal composite with the inverse collapse.
The assertion is equality of the entire graph, not just agreement on
a finite set of arguments.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L Z : Space D} {t P μ q g x y a : Obj D}
    {f j F : Obj D → Obj D}

def GraphCare (a t : Obj D) :=
  Static a Clause.operator t ∧ Static a (Clause.entry 0 1 2) t

theorem graph_demand (s : Setting W a μ) : Demand W a μ (GraphCare a) :=
  (static_demand s Clause.operator).and s (static_demand s (Clause.entry 0 1 2))

namespace Lift
variable (C : Condensed W A B t f) (J : Lift W B t f j) (h : GraphCare (level A) t)
include C J h

theorem single (u : Inside B g) (v : Inside B a) (m : SingleOn a g) :
    SingleOn (j a) (j g) := by
  have e := J.clause C h.1 u v v
  exact (operator_iff (J.large C u) (J.large C v)).mp (e.mpr ((operator_iff u v).mpr m))

theorem entry (u : Inside B g) (v : Inside B x) (w : Inside B y) :
    At (j g) (j x) (j y) ↔ At g x y :=
  (entry_at (J.large C u) (J.large C v) (J.large C w)).symm.trans
    ((J.clause C h.2 u v w).trans (entry_at u v w))

theorem transports (u : Inside B g) (v : Inside B a) (m : GraphOf a F g)
    (fixed : ∀ x, mem x a → j x=x) (fixedDomain : j a=a) :
    GraphOf a (j ∘ F) (j g) := by
  have d := J.single C h u v m.single
  rw [fixedDomain] at d
  have e (x) (k : mem x a) : At (j g) x (j (F x)) := by
    have l := m.read.mpr ⟨k,rfl⟩
    have t := (u.down l).pair (pair_ok _ _)
    have q := (J.entry C h u t.1 t.2).mpr l
    rwa [fixed _ k] at q
  refine fun z => ⟨?_,?_⟩
  · intro p
    obtain ⟨x,k,y,rfl⟩ := d.1 z p
    exact ⟨x,k,congrArg _ (d.2 _ _ _ p (e _ k))⟩
  rintro ⟨x,k,rfl⟩
  exact e _ k

end Lift

theorem AlignedHull.transport (C : AlignedHull W K A B L P t f q)
    (J : Lift W B t f j) (p : W.has (ordinal K)) (h : GraphCare (level A) t)
    (z : Z < L) (u : Inside B g) (m : GraphOf (level Z) F g) :
    GraphOf (level Z) (j ∘ F) (j g) := by
  have e := level_lower z
  exact J.transports C.toCondensed h u (e.up C.ltB.1) m
    (fun _ w => C.includes J p (e.down w)) (C.includes J p e)

#print axioms AlignedHull.transport
end GapStudy.ThreeSort.Local.Obj
