import GapNext.NumericStandard

/-! A fixed interpretation of the program relation symbols determines the full arithmetic kit, including pairing and all partial program graphs. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


theorem unique (R S : Raw W) : R=S := by
  have z : R.zero=S.zero :=
    (S.zero_graph R.zero R.zero).mp ((R.zero_graph _ _).mpr rfl)
  have a : R.S=S.S := funext fun x => (S.succ_graph x _).mp ((R.succ_graph _ _).mpr rfl)
  have l : R.left=S.left := funext fun x => (S.fst_graph x _).mp ((R.fst_graph _ _).mpr rfl)
  have r : R.right=S.right := funext fun x => (S.snd_graph x _).mp ((R.snd_graph _ _).mpr rfl)
  have t : R.lookup=S.lookup :=
    funext fun x => (S.lookup_graph x _).mp ((R.lookup_graph _ _).mpr rfl)
  have p : R.pair=S.pair := by
    funext x y
    have e := S.pair_unpair (R.pair x y)
    rwa [←l,←r,R.left_pair,R.right_pair,eq_comm] at e
  have q : R.run=S.run := funext fun c => funext fun x => funext fun y => propext
    ((R.graph c x y).symm.trans (S.graph c x y))
  cases R with | mk K =>
    cases S with | mk L =>
      cases K
      cases L
      simp only at z a l r t p q
      subst_vars
      rfl

theorem good [Nonempty N] (m : ModelOf paBase W D) (R : Raw W) : Genuine R := by
  obtain ⟨q,o,z,s,_,p⟩ := m.pa
  obtain rfl := unique q R
  exact ⟨o,z,s,p⟩

#print axioms unique
end GapStudy.GapNext.Ceiling.Numeric
