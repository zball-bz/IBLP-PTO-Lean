import JointNext.TBMS
import GapNext.CeilingSame
import YNext.Retract

/-! The open two-block cut is strictly inside the native 13–14
window, hence has a native expression. The one-sided comparison
of the computed decode of the correct physical diagram with the
true native expression is logically weaker than identifying them. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic ThreeSort.Inner Fragments Ordinal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap GapNext IBLP IBLP.Shift IBLP.WF030
open OneY.PairPTO.Window.Relax OneY.Numeric

noncomputable abbrev weakRank := size convention GapNext.Weak.W

theorem strict_window :
    size prim₂ Z2 = R (fromLimit 0 [1]) ∧
    R (fromLimit 0 [1]) < type TBMS.PTO.Before ∧
    type TBMS.PTO.Before < weakRank ∧
    weakRank = size Primitive.reading GapNext.Weak.W ∧
    weakRank = Thin.Bare.pto RealGap.tw ∧
    weakRank < rho (seedWord 3) ∧
    rho (seedWord 3) ≤ R (fromLimit 0 [2,2]) ∧ R (fromLimit 0 [2,2]) < R IBLP.B :=
  ⟨primitive_one.symm,primitive_one.trans_lt tbms_position.1,
    Dynamic.first_cap.trans (Spines.strict 7),primitive_weak.symm,
    GapNext.Weak.height_pto,Ceiling.weak_strict,YNext.two_thin.2.2.1,YNext.two_thin.2.2.2.2⟩

theorem weak_strict : seedRank 2<weakRank ∧ weakRank<seedRank 3 :=
  ⟨YNext.address.1.symm.trans_lt (one_z2.trans_lt weak_ordinals.1),Ceiling.weak_strict⟩

theorem word_at_weak :
    ∃! w : GeneratedExpr, rho w=weakRank ∧
      ZeroY.SeqLt [1,3,4,2,5,8,10,4,9,14,16] w.val.values ∧
      ZeroY.SeqLt w.val.values [1,4] ∧ ∃ i t, w.val.values=1::3::i::t := by
  obtain ⟨w,e,_⟩ := below_rho Ceiling.interval.2
  refine ⟨w,⟨e,?_,?_,PowerView.first_two (r:=0)
    (weak_strict.1.trans_eq e.symm) (e.trans_lt weak_strict.2)⟩,?_⟩
  · exact YNext.Book.lex_lt.mp (Ceiling.interval.1.trans_eq e.symm)
  · exact YNext.Book.lex_lt.mp (e.trans_lt Ceiling.interval.2)
  intro t h
  exact YNext.Book.rho_inj (h.1.trans e.symm)

theorem clock_at_weak :
    ∃! H : ℕ, fixed 1 (H+2)≤weakRank ∧ weakRank<fixed 1 (H+3) :=
  PowerView.locate (r:=0) weak_strict.1.le weak_strict.2

theorem physical_at_weak :
    ∃! X, Path IBLP.D X ∧ R X=weakRank ∧ fromLimit 0 [1] <+: X ∧
      4<X.length ∧ R X<R (fromLimit 0 [2,2]) := by
  obtain ⟨x,⟨p,e,d,h⟩,u⟩ := weak_address
  have t := e.trans primitive_weak
  exact ⟨x,⟨p,t,d,h,t.trans_lt (weak_strict.2.trans_le YNext.two_thin.2.2.1)⟩,
    fun y a => u y ⟨a.1,a.2.1.trans primitive_weak.symm,a.2.2.1,a.2.2.2.1⟩⟩

theorem decode_at_weak {X : Diagram} (p : Path IBLP.D X) (e : R X=weakRank)
    {w : GeneratedExpr} (h : rho w=weakRank) :
    ∃ v : GeneratedExpr, seedRank 2 < rho v ∧ rho v ≤ rho w ∧
      weakRank ≤ R (YNext.Book.translate v) ∧
      (∀ u : GeneratedExpr, rho v≤rho u ↔ weakRank ≤ R (YNext.Book.translate u)) := by
  have q := e.trans_lt ((weak_strict.2.trans_le YNext.two_thin.2.2.1).trans YNext.two_thin.2.2.2.2)
  let v := YNext.Book.decodeRaw X p q
  have f (u : GeneratedExpr) : rho v≤rho u ↔ weakRank≤R (YNext.Book.translate u) := by
    rw [←e]
    exact YNext.Book.adj p q
  refine ⟨v,lt_of_not_ge ?_,(f _).mpr (h.symm.trans_le (YNext.Book.translate_cost w)),
    (f _).mp le_rfl,f⟩
  intro b
  have c := (f (seedWord 2)).mp b
  have a := YNext.Book.translate_seed 0
  rw [a,←Weak.small_cases.1,YNext.address.1] at c
  exact weak_strict.1.not_ge c

#print axioms strict_window
#print axioms word_at_weak
#print axioms clock_at_weak
#print axioms physical_at_weak
#print axioms decode_at_weak
end GapStudy.Joint
