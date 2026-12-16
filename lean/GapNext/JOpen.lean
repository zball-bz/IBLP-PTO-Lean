import GapNext.JExecute

/-! Transfer the low-level ordered forest with true arithmetic, preserving the actual programs.
The argument follows Carry/OpenStrict and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.Spines
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Bare.Endpoint Bare.Endpoint.OpenBand
open Function Formula InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {n : ℕ} {p : Formula}
theorem named_open (M : Ground V) (s : NoBound M.toHeadData (k+2)) :
    ∃ K : Ground (TestExtension.extend M.toHeadData), NoBound K.toHeadData (k+2) ∧
      BareRun.Named K.toHeadData := by
  letI : Nonempty U := ⟨M.omega⟩
  have original : ∀ p ∈ loose k, TestExtension.Original p := by
    rintro p (h|rfl)
    · exact h.original
    have t := TestExtension.matrix Syntax.ask_small
    simp [Syntax.atBlock,Syntax.eachAx,Val.Bounded.every,Thin.bounded,bel,tag,
      TestExtension.Original,TestExtension.numeral,t]
  obtain ⟨K,t⟩ := (loose_models (V:=TestExtension.extend M.toHeadData) k).mp
    (fun p l => (TestExtension.valid (TestExtension.agrees _) (original p l)).mp
      ((loose_models _).mpr ⟨M,s⟩ p l))
  exact ⟨K,t,TestExtension.extension_named _ _⟩

def extended (n : ℕ) := loose n ∪ ax '' numberTruth

theorem extended_pure (h : p ∈ extended n) : p.firstOrder := by
  rcases h with h|⟨p,_,rfl⟩
  · exact loose_pure h
  exact ax_pure p

theorem transfer_open {Q : Declared.Order}
    (f : ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V), NoBound M.toHeadData (n+2) →
      BareRun.Named M.toHeadData → ModelOf numberTruth (Tests V) (Reals V) →
        IsStrictTotalOrder {x // Descent.inside (Tests V) Q.dom x}
          (fun x y => Tests V Q.rel x.val y.val) ∧
        Descent.OnDomain (Tests V) (Reals V) Q.dom Q.rel) :
    proves (extended n) Q := by
  apply (proof_iff (fun _ h => extended_pure h) _).mpr
  intro U inst V hyp
  obtain ⟨M,s⟩ := (loose_models n).mp (fun _ h => hyp _ (.inl h))
  obtain ⟨K,t,g⟩ := named_open M s
  apply (valid_wo M.toHeadData Q).mpr
  unfold Bare.Holds
  rw [← Eliminate.tests_eq]
  apply f K t g
  refine ⟨g.frame.aca.existsSet,?_⟩
  intro p e
  cases e with
  | number h =>
    rw [Eliminate.tests_eq]
    exact (valid_translation M.toHeadData p).mp (hyp _ (.inr ⟨p,h,rfl⟩))
  | induction => exact g.frame.aca.base _ .induction
  | comp a b => exact g.frame.aca.base _ (.comp a b)


theorem tree (m : ℕ) : proves (extended 0) (Declared.ofFull (SpineOrder.presentation m)) := by
  apply transfer_open
  intro U V M supply g model
  let H := M.toHeadData
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  let C := Endpoint.arithmetic g h law mix
  obtain ⟨w⟩ := prepare (k:=0) M supply g.frame h law mix (m+1)
  obtain ⟨u,e,f⟩ := Enumeration.head_bijection H M.hc (w.W.lo.trans w.W.mid) w.W.hi
  obtain ⟨s⟩ := permit w C e f
  have tr := model.transfer (fun _ => False)
  have lin : IsStrictTotalOrder ℕ (standard (SpineOrder.relation m)) := by
    rw [SpineOrder.order_eq]
    letI := SpineOrder.Transcript.ordered m
    infer_instance
  refine ⟨linearSubset tr lin (Descent.inside (Tests V) none),?_⟩
  intro Y hy prog x _
  have adm : Geo.Ad C.raw.M Y :=
    real_calc (f := id) (Eval.number H (.inl rfl)) hy
  exact SpineOrder.fixed tr C.raw s Y adm
    (fun i prev => prog i trivial fun j _ l => prev j l) x

#print axioms named_open
#print axioms tree
end GapStudy.GapNext.Spines

