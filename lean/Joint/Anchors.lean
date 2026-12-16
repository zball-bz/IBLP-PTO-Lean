import Bridge.Cost
import Tiers.Bounds
import YCompare.Iso

/-! The verified finite translator is forced on its domain by any
extension to the proposed total order. These statements do not posit
an extension. The final equivalences give independent ways to test
the two still open total calibrations. -/
namespace GapStudy.Joint
open IBLP IBLP.WF030 IBLP.Shift Ordinal
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO (rho alpha)
open GapStudy.Transport
variable {T : Diagram}

theorem at_rank (p : Path D T) (t : Beneath T) :
    letI := order_below p
    typein (priorTo T) t = R t.val := by
  letI := order_below p
  induction t using (order_below p).wf.induction with
  | h x ih =>
    have u := below_path p x
    apply le_antisymm
    · apply le_of_forall_lt
      intro a l
      obtain ⟨y,rfl⟩ := typein_surj (priorTo T) (l.trans (typein_lt_type _ _))
      have ly := (typein_lt_typein _).mp l
      rw [ih y ly]
      exact (YCompare.Flat.lt_iff (below_path p y) u).mpr ly
    apply le_of_forall_lt
    intro a l
    obtain ⟨Z,q,e,rfl⟩ := strict_path u l
    let y : Beneath T := ⟨Z,(fromD q).1,List.lt_trans e x.property.2⟩
    have ly : priorTo T y x := e
    exact (ih y ly).symm.trans_lt ((typein_lt_typein _).mpr ly)

theorem rank_one (e : OneMap) (s : OneY.Numeric.GeneratedExpr) :
    R (e s).val = rho s := by
  letI := order_below Path.belowB
  exact (at_rank Path.belowB (e s)).symm.trans (typein_apply e.toInitialSeg _)

theorem low_unique (e : OneMap) (s : YCompare.Flat.Source) :
    (e s.val).val = (YCompare.Flat.encode s).val :=
  TR.same_rank (below_path Path.belowB _) (YCompare.Flat.source_ok s).2
    ((rank_one e s.val).trans (YCompare.Flat.source_rank s))

theorem root_unique (e : OneMap) : (e YCompare.Flat.root).val = YCompare.Flat.pair :=
  TR.same_rank (below_path Path.belowB _) YCompare.Flat.pair_path
    ((rank_one e _).trans YCompare.Flat.root_rank)

theorem one_test :
    R IBLP.B = pto bareScheme ↔ ∃! _e : OneMap, True := by
  rw [external_ordinal]
  exact one_iff

theorem omega_test :
    R J = pto Window.unionTheory ↔ ∃! _e : OmegaMap, True := by
  rw [Window.exact_union]
  exact omega_iff

/-- This only needs the two adjacent seed calibrations. -/
theorem within (d : ℕ) (h : 0 < d)
    (l : R (F d) = OmegaY.PTO.b (d+1)) (u : R (F (d+1)) = OmegaY.PTO.b (d+2)) :
    R (F d) ≤ pto (Window.single d) ∧ pto (Window.single d) ≤ Original.G d h ∧
      Original.G d h < R (F (d+1)) := by
  obtain ⟨a,b,m,n⟩ := Window.interval d h
  exact ⟨l.trans_le a,b,(m.trans_lt n).trans_eq u.symm⟩

#print axioms at_rank
#print axioms low_unique
#print axioms root_unique
#print axioms one_test
#print axioms omega_test
#print axioms within
end GapStudy.Joint
