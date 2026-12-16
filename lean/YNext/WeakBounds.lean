import YNext.MultiUpper
import YNext.MultiFitted

/-! Genuine all-dimensional upper comparisons, obtained from
physical F_d blocks. There is still one seed of slack in the
individual comparison. The upper bound on their supremum is sharp
as a candidate and has no index shift. -/
namespace YNext.Omega
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO OmegaY.PTO.Gap Thin Bare
open GapStudy GapStudy.History
open YNext.Inside YNext.Inside.Language.Multi

theorem F_program (d h : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ proves (Window.single (d+1)) (Declared.ofFull P)
      ∧ Shift.R (op (F (d+1)) (h+2))<P.otp ∧ P.otp≤Bare.pto (Window.single (d+1)) := by
  apply Prices.witness ((sound030.ofPath (F_path _)).next _)
  intro B v T
  letI : Dimension B := ⟨d⟩
  exact read_F T v h

theorem F_upper (d : ℕ) : Shift.R (F (d+1))≤Bare.pto (Window.single (d+1)) := by
  rw [expand_lim (sound030.ofPath (F_path _)) (LongTiles.positive d)]
  refine ciSup_le fun h => ?_
  obtain ⟨P,_,_,u,v⟩ := F_program d h
  exact u.le.trans v

theorem F_interval (d : ℕ) (pos : 0<d) :
    Shift.R (F d)≤Bare.pto (Window.single d) ∧ Bare.pto (Window.single d)≤Original.G d pos ∧
      Original.G d pos≤mu (d+1) 7 ∧ mu (d+1) 7<b (d+2) := by
  have h := (Window.interval d pos).2
  exact ⟨by cases d with | zero => omega | succ d => exact F_upper d,h⟩

theorem F_strict (d : ℕ) (pos : 0<d) : Shift.R (F d)<b (d+2) := by
  obtain ⟨u,v,w,p⟩ := F_interval d pos
  exact ((u.trans v).trans w).trans_lt p

theorem J_upper : Shift.R J≤omegaType := by
  rw [J_sup]
  refine ciSup_le fun i => ?_
  exact (F_strict (i+2) (by omega)).le.trans (OmegaY.PTO.rho_lt (root _)).le

theorem address_upper : Shift.R (fromLimit 0 [3,0,1,1,1])≤omegaType := by
  change Shift.R (ones 3)≤omegaType
  rw [J_eq];exact J_upper

#print axioms F_program
#print axioms F_interval
#print axioms F_strict
#print axioms J_upper
#print axioms address_upper
end YNext.Omega
