import ZThree.PanelDecision

/-! Closure under both projections of a pair and exact preservation
of the pair constructor. This is needed when a query carries an
earlier endpoint and a numerical slot in one argument. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B : Space D} {a b t μ x y z : Obj D} {f j : Obj D → Obj D}

def PairCare (a t : Obj D) :=
  Static a (Clause.pair 0 1 2) t ∧ ∀ x y, mem (pair x y) t → mem x t ∧ mem y t

theorem pair_care_demand (s : Setting W (level A) μ) :
    Demand W (level A) μ (PairCare (level A)) := by
  let F := fun w x => ∃ y : Obj D, before y w ∧ w=pair x y
  let G := fun w y => ∃ x : Obj D, before x w ∧ w=pair x y
  have p : LocalRelation W F := by
    intro X τ w x m l
    refine Plain.existsPart true m ?_
    intro Y υ π n y k
    exact Plain.pair (n.pull m) (n.pull l) k
  have q : LocalRelation W G := by
    intro X τ w y m l
    refine Plain.existsPart true m ?_
    intro Y υ π n x k
    exact Plain.pair (n.pull m) k (n.pull l)
  have r := (Demand.witness s p).and s (Demand.witness s q)
  refine ((static_demand s (Clause.pair 0 1 2)).and s r).weaken ?_
  rintro t _ d ⟨c,l,k⟩
  refine ⟨c,?_⟩
  intro x y m
  obtain ⟨a,b⟩ := ((mem_level _ _).mp (d _ m)).pair (pair_ok _ _)
  obtain ⟨z,u,_,_,e⟩ := l _ m ⟨x,(mem_level _ _).mpr a,y,(before_pair _ _).2,rfl⟩
  obtain ⟨w,v,_,_,g⟩ := k _ m ⟨y,(mem_level _ _).mpr b,x,(before_pair _ _).1,rfl⟩
  exact ⟨(pair_injective e).1.symm ▸ u,(pair_injective g).2.symm ▸ v⟩

theorem on_pair_at (r : Inside A z) (s : Inside A x) (u : Inside A y) :
    On A (values z x y) (Clause.pair 0 1 2) ↔ z=pair x y :=
  (on_pair _ _ _ (σ:=values z x y) r s u).trans (pair_iff _ _ _)

namespace Lift
variable (C : Condensed W A B t f) (J : Lift W B t f j) (p : PairCare (level A) t)
include C J p

theorem paired (d : Inside B z) (u : Inside B x) (v : Inside B y) :
    j z=pair (j x) (j y) ↔ z=pair x y :=
  (on_pair_at (J.large C d) (J.large C u) (J.large C v)).symm.trans
    ((J.clause C p.1 d u v).trans (on_pair_at d u v))

theorem unpair (d : Inside B z) (e : j z=pair x y) :
    ∃ u v, Inside B u ∧ Inside B v ∧ z=pair u v ∧ j u=x ∧ j v=y := by
  obtain ⟨l,k⟩ := p.2 x y (e ▸ J.into z d)
  have u := C.iso.image _ ⟨l,C.inside l⟩
  have v := C.iso.image _ ⟨k,C.inside k⟩
  have a := J.undo C l
  have b := J.undo C k
  exact ⟨_,_,u,v,(J.paired C p d u v).mp (by rw [a,b,e]),a,b⟩

end Lift
#print axioms Lift.unpair
end GapStudy.ThreeSort.Local.Obj
