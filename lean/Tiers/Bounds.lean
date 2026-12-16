/-
The model readout adapts BuildRows.proof in OneYTruth/Gap/CofinalRows.lean,
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0. See ../LICENSE-WO-PTO-Lean. Here the positive dimension
is exactly the arity, in the original language.
-/
import Tiers.Rows
import GapBridge.Seven

namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin.Canonical

namespace Window
open TestExtension
variable {U : Type} {V : ℕ → U → U → Prop} {k i : ℕ}

theorem stack_frame [Nonempty U] (M : Ground V) (s : Supply M.toHeadData (k+1))
    (g : BareRun.Named M.toHeadData) (r : ℕ) :
    Valid (Tests V) (Reals V) (OmegaY.PTO.Sentence.scheme (k+1) r) := by
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  let H := M.toHeadData
  letI := numOrder H
  let F := g.frame
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  obtain ⟨T,R,rep,rows⟩ := RowRec.Stacked.rows s (PairGraph.binary H F A law plus times) D h r
  obtain ⟨L⟩ := HullCatalog.listings H M.hc M.vl
  have chains := HullClosure.chains rep F h law mix M.hc M.no L
  exact (HullClosure.codes F h law mix M.hc M.no rep rows chains
    (fun n f c _ b l _ p => DiagramCode.close F h law mix rep n f c b l p)).valid

theorem stack_real [Nonempty U] (M : Ground V) (s : Supply M.toHeadData (k+1)) (r : ℕ) :
    Valid V (fun _ => True) (reflectAx (k+1) r) := by
  let H := M.toHeadData
  obtain ⟨K⟩ := (base_iff (V:=extend H)).mp (fun p b =>
    (TestExtension.valid (agrees H) (TestExtension.sentences (base_in b 0 true))).mp
      (base_iff.mpr ⟨M⟩ p b))
  have pr := (Window.valid K.toHeadData (k+1)).mp ((TestExtension.valid (agrees H) (orig _)).mp
    ((Window.valid H _).mpr s))
  apply (Bare.valid_translation H _).mpr
  rw [← Eliminate.tests_eq]
  exact stack_frame K pr (extension_named _ _) r

theorem stacked (k r : ℕ) : ded (single (k+1)) (reflectAx (k+1) r) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne _ h
  have u := fun p a => (Defined.pure_valid ne (single_first a)).mp (h p a)
  obtain ⟨M⟩ := (base_iff (V:=W)).mp (fun p b => u p (.inl b))
  apply (Defined.pure_valid ne (Eliminate.first (tr_pure _))).mpr
  exact stack_real M ((Window.valid M.toHeadData _).mp (u _ (.inr rfl))) r

theorem common_program (k r : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ Ordinal.type (Fair.Lt (k+1) r) ≤ P.otp ∧
      proves (single (k+1)) (Declared.ofFull P) ∧
      ∀ i, k ≤ i → Original.proves i (Declared.ofFull P) := by
  obtain ⟨P,t,p,g⟩ := Single.one_strong (k+1) r
  let L : Set Formula := {q | Bare.Base q ∨ q=reflectAx (k+1) r}
  have u : proves L (Declared.ofFull P) := by
    apply read_strong _ (fun _ a => .inl a) _ p
    · rintro _ (b|rfl)
      · exact b.first
      exact reflect_first _ _
    intro q h
    rw [Set.mem_singleton_iff.mp h]
    exact .inr rfl
  have a : proves (single (k+1)) (Declared.ofFull P) := by
    apply Derives.cut u
    rintro _ (b|rfl)
    · exact .hyp (.inl b)
    exact stacked _ _
  exact ⟨P,t,g,a,fun _ l => high_window (Nat.succ_le_succ l) a⟩

theorem stacked_lower (k : ℕ) : b (k+2) ≤ pto (single (k+1)) := by
  apply (fixed_fair_lub (k+1)).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨P,_,l,p,_⟩ := common_program k r
  exact l.trans ((Declared.full_le P).trans (otp_le p))

theorem interval (d : ℕ) (pos : 0 < d) :
    b (d+1) ≤ pto (single d) ∧ pto (single d) ≤ Original.G d pos ∧
    Original.G d pos ≤ mu (d+1) 7 ∧ mu (d+1) 7 < b (d+2) := by
  cases d with
  | zero => omega
  | succ k => exact ⟨stacked_lower k,fixed_upper k,FiniteBound.upper_dim (k+1) pos⟩

theorem interlace (k : ℕ) :
    pto (single (k+1)) ≤ Original.pto k ∧ Original.pto k < pto (single (k+2)) :=
  ⟨fixed_upper k,(FiniteBound.strict k).trans_le (stacked_lower (k+1))⟩

theorem strictly_increasing : StrictMono (fun k : ℕ => pto (single (k+1))) :=
  strictMono_nat_of_lt_succ fun k => (interlace k).1.trans_lt (interlace k).2

theorem first_interval :
    OneY.PairPTO.alpha ≤ pto (single 1) ∧ pto (single 1) ≤ Original.G 1 (by decide) ∧
    Original.G 1 (by decide) < pto (single 2) := by
  exact ⟨rank_calibration.2.symm.trans_le (stacked_lower 0),interlace 0⟩

theorem unprovable_next (k : ℕ) : ¬ ded (theory true k) (ax (k+2)) := by
  intro d
  apply (interlace k).2.not_ge
  refine pto_le fun Q p => Original.rank_le (A:=Q) ?_
  apply Derives.cut p
  rintro _ (b|rfl)
  · exact .hyp (base_in b _ _)
  exact d

#print axioms stacked
#print axioms common_program
#print axioms stacked_lower
#print axioms interval
#print axioms interlace
#print axioms strictly_increasing
#print axioms first_interval
#print axioms unprovable_next

end Window
end GapStudy
