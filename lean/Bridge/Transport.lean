import Bridge.Steps
import Weak.Join
import OneYTruth.OmegaPTO

/-! What an order calibration alone would buy. All numerical equalities
in this file are inputs to equivalences. No algorithm for ordinal
comparison between different notations is assumed. -/
namespace GapStudy.Transport
open IBLP IBLP.WF030 IBLP.Shift Ordinal
open OneY.PairPTO
variable {T : Diagram} {A C : Type} {s : A → A → Prop} {t : C → C → Prop}

theorem unique [IsWellOrder A s] [IsWellOrder C t] (f g : s ≃r t) : f = g := by
  apply RelIso.ext
  intro x
  apply (typein_inj t).mp
  exact (typein_apply f.toInitialSeg x).trans (typein_apply g.toInitialSeg x).symm

theorem iso_iff [IsWellOrder A s] (p : Path D T) :
    R T = type s ↔ ∃! _e : s ≃r priorTo T, True := by
  letI := order_below p
  rw [← strict_rank p]
  constructor
  · intro h
    obtain ⟨e⟩ := type_eq.mp h.symm
    exact ⟨e,trivial,fun g _ => unique g e⟩
  rintro ⟨e,_,_⟩
  exact e.ordinalType_congr.symm

abbrev OneMap := OneY.Numeric.GeneratedLt ≃r priorTo IBLP.B
abbrev OmegaMap := OmegaY.PTO.Before ≃r priorTo J

theorem one_iff : R IBLP.B = alpha ↔ ∃! _e : OneMap, True := iso_iff Path.belowB

theorem omega_iff : R J = OmegaY.PTO.omegaType ↔ ∃! _e : OmegaMap, True := iso_iff J_path

theorem paths (p : Path D T) (e : s ≃r priorTo T) (x y : A) :
    s x y ↔ Descent (e x).val (e y).val :=
  e.map_rel_iff.symm.trans (sound030.order (below_path p _) (below_path p _)).symm

theorem one_paths (e : OneMap) (x y : OneY.Numeric.GeneratedExpr) :
    OneY.Numeric.StrictDescent x.val y.val ↔ Descent (e x).val (e y).val :=
  (OneY.PairPTO.rho_lt_iff x y).symm.trans
    ((typein_lt_typein OneY.Numeric.GeneratedLt).trans (paths Path.belowB e x y))

theorem omega_paths (e : OmegaMap) (x y : OmegaY.Expansion.Dynamics.GeneratedExpr) :
    OmegaY.Expansion.Dynamics.Desc x.val y.val ↔ Descent (e x).val (e y).val :=
  (OmegaY.PTO.before_iff x y).symm.trans (paths J_path e x y)

/-- The source and target of a step may be finitely many moves apart. -/
theorem one_runs (e : OneMap) {x y : OneY.Numeric.GeneratedExpr}
    (d : OneY.Numeric.StrictDescent x.val y.val) :
    Generated op (e y).val (e x).val ∧ Generated fs (e y).val (e x).val := by
  have q := (one_paths e x y).mp d
  have a := below_path Path.belowB (e y)
  have b := below_path Path.belowB (e x)
  have t := sound030.ofPath a
  have z := TR.order_path a b (des_lt t q).le
  exact ⟨t.paths.mpr z,t.fundamental.mpr z⟩

theorem omega_runs (e : OmegaMap) {x y : OmegaY.Expansion.Dynamics.GeneratedExpr}
    (d : OmegaY.Expansion.Dynamics.Desc x.val y.val) :
    Generated op (e y).val (e x).val ∧ Generated fs (e y).val (e x).val := by
  have q := (omega_paths e x y).mp d
  have a := below_path J_path (e y)
  have b := below_path J_path (e x)
  have t := sound030.ofPath a
  have z := TR.order_path a b (des_lt t q).le
  exact ⟨t.paths.mpr z,t.fundamental.mpr z⟩

#print axioms one_iff
#print axioms omega_iff
#print axioms one_paths
#print axioms omega_paths
#print axioms one_runs
#print axioms omega_runs
end GapStudy.Transport
