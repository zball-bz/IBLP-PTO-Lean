import YNext.OneYExact
import Bridge.External
import OneYTruth.ACA

/-! Consequences at the exact 02 cut. The first assertion retains a
comparison program and a finite bare proof, as well as both strict
rank bounds. -/
namespace YNext.Calibration
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO OmegaY.PTO.Gap Thin Bare Bare.Reglue
open GapStudy GapStudy.History


theorem band_program (d : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ Bare.proves (plus (2*d+8)) (Declared.ofFull P) ∧
      Shift.R (Bands.X d)<P.otp ∧ P.otp<seedRank (2*d+9) := by
  have s := sound030.ofPath (Bands.std d)
  have p := Inside.via_models (n:=2*d+8) s (by
    intro B
    obtain ⟨t⟩ := Inside.Case.table B
    exact t.valid (Inside.Language.read_band t d (by omega)))
  obtain ⟨P,u,h,v⟩ := Reglue.larger_in (Γ:=plus (2*d+8)) (fun _ h => .inl h)
    (fun _ b => plus_pure b) (Forest.effective s) p
  exact ⟨P,u,h,(Forest.dominates s).trans v,
    (Declared.full_le P).trans_lt (global_strict (by omega) h)⟩

theorem external :
    Shift.R IBLP.B=Bare.pto localScheme ∧ Shift.R IBLP.B=Bare.pto openScheme ∧
      Shift.R IBLP.B=Bare.pto bareScheme :=
  ⟨two.trans three_unions.1.symm,two.trans three_unions.2.1.symm,two.trans three_unions.2.2.symm⟩

theorem finite :
    Shift.R IBLP.B=(⨆ k : ℕ, Bare.pto (minus (k+1))) ∧
      Shift.R IBLP.B=(⨆ k : ℕ, Bare.pto (plus (k+1))) :=
  ⟨two.trans Bare.finite_sup.1.symm,two.trans Bare.finite_sup.2.symm⟩

theorem strict_bare {Q : Declared.Order} (p :
    Bare.proves bareScheme Q ∨ Bare.proves localScheme Q ∨ Bare.proves openScheme Q) :
    ∃ d, Q.otp<Shift.R (Bands.X d) := by
  have v : Bare.proves bareScheme Q :=
    p.elim id (fun q => q.elim (local_proof _).mp (open_proof _).mp)
  obtain ⟨d,h⟩ := (bare_proof _).mp v
  exact ⟨d,(Bare.global_strict (Nat.succ_pos d) (Q:=Q) h).trans_le (Tower.levels d)⟩

theorem covered (β : Ordinal.{0}) :
    β<Shift.R IBLP.B ↔
      ∃ P : Presentation, NoSearch P.index ∧ Bare.proves bareScheme (Declared.ofFull P) ∧
        β<P.otp := by
  constructor
  · intro p
    obtain ⟨_,d,a⟩ := YCompare.cover_step (sound030.ofPath Path.belowB) p
    rw [fs,if_neg (by decide : (active IBLP.B).pivot≠0)] at a
    obtain ⟨P,x,h,l,_⟩ := band_program d
    exact ⟨P,x,(bare_proof _).mpr ⟨2*d+7,h⟩,a.trans_lt l⟩
  rintro ⟨P,_,h,t⟩
  obtain ⟨d,v⟩ := strict_bare (Q:=Declared.ofFull P) (.inl h)
  exact ((t.trans_le (Declared.full_le P)).trans v).trans (Tower.strict_block d)

theorem gap_witness :
    ∃ P : Presentation, NoSearch P.index ∧ Original.proves 0 (Declared.ofFull P) ∧
      Shift.R IBLP.B<P.otp ∧ ¬Bare.proves bareScheme (Declared.ofFull P) ∧
      ¬Bare.proves localScheme (Declared.ofFull P) ∧ ¬Bare.proves openScheme (Declared.ofFull P) := by
  obtain ⟨P,h,p,w⟩ := Original.G1_witness
  have t := two.trans_lt w
  have y : ¬(Bare.proves bareScheme (Declared.ofFull P) ∨ Bare.proves localScheme (Declared.ofFull P) ∨
      Bare.proves openScheme (Declared.ofFull P)) := by
    intro g
    obtain ⟨d,x⟩ := strict_bare g
    exact (t.trans_le (Declared.full_le P)).not_ge (x.trans (Tower.strict_block d)).le
  exact ⟨P,h,p,t,fun b => y (.inl b),fun b => y (.inr (.inl b)),fun b => y (.inr (.inr b))⟩

theorem oneY :
    Shift.R IBLP.B=woPTO aca₀ pairAxioms ∧ Shift.R IBLP.B=woPTO aca₀ geometricAxioms ∧
    Shift.R IBLP.B=woPTO strongBase pairAxioms ∧ Shift.R IBLP.B=woPTO strongBase geometricAxioms :=
  ⟨two.trans oneY_pto.1.symm,two.trans oneY_pto.2.symm,two.trans oneY_strong_pto.1.symm,
    two.trans oneY_strong_pto.2.symm⟩

theorem weak_omega :
    Shift.R IBLP.B=b 2 ∧ Shift.R IBLP.B=woPTO aca₀ (theoryAt 1) ∧
    Shift.R IBLP.B=woPTO strongBase (theoryAt 1) ∧
    Shift.R IBLP.B<Original.G 1 (by decide) ∧ Original.G 1 (by decide)<omegaType := by
  have q := two.trans rank_calibration.2.symm
  obtain ⟨v,w⟩ := seed_exact 2 (by decide)
  exact ⟨q,q.trans v,q.trans w,two.trans_lt Original.one_y_lt_G1,Original.G1_interval.2⟩

#print axioms band_program
#print axioms external
#print axioms covered
#print axioms gap_witness
#print axioms oneY
#print axioms weak_omega
end YNext.Calibration
