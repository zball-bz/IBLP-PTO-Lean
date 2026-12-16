/-
Guard construction adapted from OneYTruth/ACA/Strong.lean and the
previous Carry/OpenGuard.lean proof. Original WO-PTO-Lean revision
b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0.
See ../LICENSE-WO-PTO-Lean. Here we work over an actual third-order
fragment. Only the auxiliary comparison index changes during discharge.
-/
import IBLPHistory.Finite
import Carry.OpenRoot

namespace GapStudy.History
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open scoped Classical

theorem protect {A : Presentation} (ns : NoSearch A.index)
    {s : Set Formula} (fin : s.Finite) (u : s ⊆ numberTruth) :
    ∃ Q : Presented, (∀ M : ThreeSort.Model, Numeric M →
      (Extends s M → Induct (Arithmetic.Reals M) (M.pred (indexOf A.index))) →
      WO M Q.declared) ∧ A.otp < Q.otp := by
  obtain ⟨Q,p,⟨g,t⟩,r⟩ := Raw.finite_check Raw.certified_relation s fin Raw.PR.id
  let P : Raw.Pred := fun R x => Q R (R.pair x R.zero)
  have test : Raw.PRPred P := p.pre (Raw.PR.id.pair Raw.PR.zero)
  have facts : Raw.AllFacts s standard := fun _ h => (u h).2
  have full := Raw.compare_contains (P:=P) A ⟨g,fun x m => t x _ m facts⟩
  obtain ⟨c,hc,h⟩ := Raw.kb_pr (Raw.active_pr A ns test)
  have eq {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) : W (indexOf (Raw.bit c)) = Raw.compare A P R := by
    funext x y
    apply propext
    rw [R.test]
    change R.run (Raw.bit c) _ R.one ↔ _
    simp only [R.bit_iff c hc,h,R.left_pair,R.right_pair,Raw.compare]
  let S := RawModel.standardModel
  letI : IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)) :=
    Raw.standard_wellorder A ns test
  have run (x y) : (Raw.bit c).eval (Nat.pair x y) =
      Part.some (if Raw.compare A P S x y then 1 else 0) := by
    have tr := S.test (Raw.bit c) x y
    rw [eq S] at tr
    apply Part.eq_some_iff.mpr
    split
    · next e => exact tr.mp e
    · next e => exact (S.bit_output c hc (S.pair x y)).resolve_right (mt tr.mpr e)
  let T : Presentation := ⟨Raw.bit c,Raw.compare A P S,run,
    inferInstanceAs (IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)))⟩
  refine ⟨present T (Raw.bit_noSearch hc),?_,
    (Geo.GuardKB.strict_type _ _ _ _ full).trans_eq (present_type T (Raw.bit_noSearch hc)).symm⟩
  intro M m pr
  letI := M.num
  let W := M.pred
  let D := Arithmetic.Reals M
  obtain ⟨O,order,z,succ,pred,_⟩ := m.pa
  obtain ⟨U,hu⟩ := m.existsSet
  obtain ⟨l,zero,R,_⟩ := RawModel.of_raw O order z succ pred (m.ti_with hu)
  have lin : IsStrictTotalOrder M.N (M.pred (indexOf (Raw.bit c))) := by
    rw [eq R]
    exact Geo.GuardKB.internal_strict (Raw.admissible R (Raw.active_pr A ns test))
      (Raw.len_fn R) (fun f b => Raw.digit_fn R f b)
  apply present_true m _ _ lin
  intro Y hy prog
  obtain ⟨l',zero',B,hB⟩ := RawModel.of_raw O order z succ pred (m.ti_with hy)
  have tB : Geo.TI B.M (M.pred (indexOf (Raw.bit c))) := by
    rw [eq B]
    apply Raw.compare_ti A ns test
    rintro ⟨f,_,path⟩
    have all : Raw.AllFacts s W := by
      apply r B f B.zero
      intro k
      obtain ⟨x,q,b,a⟩ := path k
      exact ⟨x,b,a,q⟩
    have good : ∀ p ∈ s, Valid W D p := by
      intro p mem ρ η _
      exact (p.forget_real (u mem).1 W D (fun _ => False) ρ η).mpr (all p mem ρ)
    have ind := pr good
    intro Z hz
    rw [Geo.Ad,hB] at hz
    exact ind Z (m.closed hy hz)
  have y : Geo.Ad B.M Y := by
    rw [Geo.Ad,hB]
    exact Definable.predicate W Y
  exact tB Y y prog

#print axioms protect

theorem discharge {r : ℕ} {A : Presentation} (ns : NoSearch A.index)
    (d : ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → TrueArithmetic M →
      Induct (Arithmetic.Reals M) (M.pred (indexOf A.index))) :
    ∃ Q : Presented, Fragments.proven reading (Tagged.T r) Q ∧ A.otp < Q.otp := by
  obtain ⟨s,fin,u,pr⟩ := finite_induction (Q:=A) d
  obtain ⟨Q,h,l⟩ := protect ns fin u
  exact ⟨Q,(level_WO _ _).mpr fun M m lev => h M m (pr M m lev),l⟩

#print axioms discharge
end GapStudy.History
