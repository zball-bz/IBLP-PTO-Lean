/-
The model readout adapts BuildRows.proof in OneYTruth/Gap/CofinalRows.lean,
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0. See ../LICENSE-WO-PTO-Lean. Here a fixed arity is proved
at every dimension at least two larger, in the original language.
-/
import Bridge.Rows
import Bridge.External
import Bridge.Projection

namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin.Canonical

def translate (p : Formula) : Formula := Eliminate.translate (Reduct.tr p)

def reflectAx (k r : ℕ) := translate (OmegaY.PTO.Sentence.scheme k r)

theorem base_in {p : Formula} (b : Bare.Base p) (i : ℕ) (ex : Bool) :
    p ∈ theory ex i := by
  cases b with
  | outerBase b => exact .outerBase b
  | choice => exact .choice
  | hc => exact .hc
  | vl => exact .vl
  | noEnum => exact .noEnum

namespace Window
open GridFormula TestExtension

theorem letter_orig (d j : ℕ) : Original (letter d j) := by
  have e (bs : List ℕ) (n : ℕ) : Original (GridFormula.word bs n) := by
    induction bs generalizing n with
    | nil => simp [GridFormula.word,Formula.all,Original,bel]
    | cons _ _ ih => simp [GridFormula.word,TestExtension.pair,Original,bel,alt,ih]
  exact ⟨trivial,e _ _⟩

theorem orig (d : ℕ) : Original (ax d) := by
  have e (d i j : ℕ) : Original (GridFormula.earlier d i j) := by
    induction d generalizing i j with
    | zero => simp [GridFormula.earlier,Original]
    | succ _ ih => simp [GridFormula.earlier,Original,TestExtension.pair,alt,bel,ih]
  simp [ax,tag,totalAx,orderAx,slot,Original,Formula.all,Formula.imp,bel,letter_orig,
    TestExtension.history,TestExtension.atRow,e,TestExtension.entry]

variable {U : Type} {V : ℕ → U → U → Prop} {k i : ℕ}

theorem read_frame [Nonempty U] (M : Ground V) (s : Supply M.toHeadData (k+2))
    (g : BareRun.Named M.toHeadData) (r : ℕ) :
    Valid (Tests V) (Reals V) (OmegaY.PTO.Sentence.scheme k r) := by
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
  obtain ⟨T,R,rep,rows⟩ := RowRec.Padded.rows s (PairGraph.binary H F A law plus times) D h r
  obtain ⟨L⟩ := HullCatalog.listings H M.hc M.vl
  have chains := HullClosure.chains rep F h law mix M.hc M.no L
  exact (HullClosure.codes F h law mix M.hc M.no rep rows chains
    (fun n f c _ b l _ p => DiagramCode.close F h law mix rep n f c b l p)).valid

theorem read_real [Nonempty U] (M : Ground V) (s : Supply M.toHeadData (k+2)) (r : ℕ) :
    Valid V (fun _ => True) (reflectAx k r) := by
  let H := M.toHeadData
  obtain ⟨K⟩ := (base_iff (V:=extend H)).mp (fun p b =>
    (TestExtension.valid (agrees H) (TestExtension.sentences (base_in b 0 true))).mp
      (base_iff.mpr ⟨M⟩ p b))
  have pr := (Window.valid K.toHeadData (k+2)).mp ((TestExtension.valid (agrees H) (orig _)).mp
    ((Window.valid H _).mpr s))
  apply (Bare.valid_translation H _).mpr
  rw [← Eliminate.tests_eq]
  exact read_frame K pr (extension_named _ _) r

def single (d : ℕ) : Set Formula := {p | Bare.Base p ∨ p = ax d}

theorem single_first {d : ℕ} {p : Formula} (h : p ∈ single d) : p.firstOrder := by
  rcases h with b|rfl
  · exact b.first
  exact first d

theorem read (k r : ℕ) : ded (single (k+2)) (reflectAx k r) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne _ h
  have u := fun p a => (Defined.pure_valid ne (single_first a)).mp (h p a)
  obtain ⟨M⟩ := (base_iff (V:=W)).mp (fun p b => u p (.inl b))
  apply (Defined.pure_valid ne (Eliminate.first (tr_pure _))).mpr
  exact read_real M ((Window.valid M.toHeadData _).mp (u _ (.inr rfl))) r

theorem high_window {d : ℕ} (l : d ≤ i+1) {p : Formula}
    (h : ded (single d) p) : ded (theory true i) p := by
  apply Bare.Reglue.transfer (fun _ a => single_first a) (fun _ a => Sentences.first a) _ h
  intro U _ W b
  obtain ⟨M⟩ := (model_iff (V:=W)).mp b
  rintro _ (z|rfl)
  · exact b _ (base_in z _ _)
  exact (Window.valid M.toHeadData d).mpr (supply_from M l)
end Window

theorem high_reflection {k i : ℕ} (r : ℕ) (l : k+1 ≤ i) :
    ded (theory true i) (reflectAx k r) :=
  Window.high_window (by omega) (Window.read k r)

#print axioms Window.orig
#print axioms Window.read
#print axioms Window.high_window
#print axioms high_reflection
#print axioms base_in
end GapStudy
