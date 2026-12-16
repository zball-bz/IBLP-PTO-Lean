import YNext.BandsExact
import YNext.OneYPrograms
import YNext.Retract

/-! Distinguish a concrete integer address from the full 02 cut
and from a weak omega-Y seed with the same two printed entries. -/
namespace YNext.Calibration
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO OmegaY.PTO.Gap Thin Bare Bare.Reglue
open GapStudy GapStudy.History


theorem cuts (n : ℕ) (p : 2≤n) :
    Shift.R (fromLimit 0 [2,n])=seedRank (n+1) ∧
    Shift.R (fromLimit 0 [2,n])=Bare.pto (minus n) ∧
    Shift.R (fromLimit 0 [2,n])=Bare.pto (plus n) ∧
    (seedWord (n+1)).val.values=[1,n+2] ∧ (root n).val.val=[1,n+2] ∧
    Shift.R (fromLimit 0 [2,n])<Shift.R IBLP.B ∧ Shift.R IBLP.B≤b n := by
  obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
  have e := (address_integer d).1
  obtain ⟨v,w⟩ := Bare.integer_points (Nat.succ_pos (d+1))
  exact ⟨e,e.trans v.symm,e.trans w.symm,rfl,rfl,e.trans_lt ((rho_lt_alpha _).trans_eq two.symm),
    weak_omega.1.trans_le (b_strict.monotone p)⟩

theorem lifted_equal (d : ℕ) :
    Book.translate (seedWord (d+2))=Bands.X d ∧
      Shift.R (Book.translate (seedWord (d+2)))=rho (seedWord (d+2)) ∧
      Book.decodeRaw (Bands.X d) (Bands.std d) (Tower.strict_block d)=seedWord (d+2) := by
  have t := Book.translate_seed d
  refine ⟨t,(congrArg Shift.R t).trans (band_exact d),?_⟩
  have u := Book.decode_encode (seedWord (d+2))
  have p : Book.encode (seedWord (d+2))=
      (⟨Bands.X d,(fromD (Bands.std d)).1,
        (Book.raw_lt (Bands.std d) Path.belowB).mp (Tower.strict_block d)⟩ : Book.Below) :=
    Subtype.ext t
  rw [p] at u
  exact u

theorem child_program (d h : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ Bare.proves (plus (d+1)) (Declared.ofFull P) ∧
      Shift.R (op (Bands.X d) (h+2))<P.otp ∧ P.otp<Shift.R (Bands.X d) := by
  have s := (sound030.ofPath (Bands.std d)).next (h+2)
  have p := Inside.via_models (n:=d+1) s (by
    intro B
    obtain ⟨t⟩ := Inside.Case.table B
    exact t.valid (Inside.Language.child_good t d h (Nat.lt_succ_self _)))
  obtain ⟨P,u,w,v⟩ := Reglue.larger_in (Γ:=plus (d+1)) (fun _ h => .inl h)
    (fun _ b => plus_pure b) (Forest.effective s) p
  exact ⟨P,u,w,(Forest.dominates s).trans v,
    ((Declared.full_le P).trans_lt (global_strict (Nat.succ_pos _) w)).trans_eq (band_exact d).symm⟩

theorem integer_covered (d : ℕ) (β : Ordinal.{0}) :
    β<Shift.R (Bands.X d) ↔ ∃ P : Presentation, NoSearch P.index ∧
      Bare.proves (plus (d+1)) (Declared.ofFull P) ∧ β<P.otp := by
  constructor
  · intro p
    rw [expand_lim (sound030.ofPath (Bands.std d)) (Inside.Tables.positive d),
      Ordinal.lt_iSup_iff] at p
    obtain ⟨i,l⟩ := p
    obtain ⟨P,h,t,u,_⟩ := child_program d i
    exact ⟨P,h,t,l.trans u⟩
  rintro ⟨P,_,v,h⟩
  exact ((h.trans_le (Declared.full_le P)).trans (global_strict (Nat.succ_pos d) v)).trans_eq
    (band_exact d).symm

#print axioms cuts
#print axioms lifted_equal
#print axioms child_program
#print axioms integer_covered
end YNext.Calibration
