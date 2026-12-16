import GapNext.Protected

/-! Choose the next old point above any request. It also receives every earlier
protected edge whose charge was already covered. Target agreements use each table only locally. -/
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


structure High (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) (q y : Axis H) : Prop where
  lt : q < y
  inside : y < a H
  hit : Hit H A k q y
  join : ∀ {t x}, t ≤ q → x < y → Hit H A k t x → Linked H A k t x y

theorem climb (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (F : Frame V (fun _ => True)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V)) (vl : Constructible Truth.checks (part V))
    (no : ¬∃ f, Graph.Surj V f H.omega H.height) (s : NoBound H (k+2))
    (q : Axis H) (l : q < a H) (z : Axis H) (t : z < a H) :
    letI := numOrder H
    ∃ y, z < y ∧ High H A k q y := by
  letI := numOrder H
  obtain ⟨W,w⟩ := table_for P D h s l
  obtain ⟨proj⟩ := EdgeCode.projections F A h.zero h.succ law mix
  obtain ⟨listing⟩ := HullCatalog.listings H hc vl
  have search : Search.Query H (edges (k+1) W) := Endpoint.query (k+1) w.1
  have chains := Search.chain P D h search ⟨listing,proj,no⟩ F hc
  obtain ⟨L⟩ := chains (max z q) (max_lt t l)
  obtain ⟨p,m,hp⟩ := L.cut A proj no
  obtain ⟨zp,qp⟩ := max_lt_iff.mp m
  have rows := all_old w l
  have early := Endpoint.first (d:=k+1) hp.lt w.1
  have up := OpenBand.initial rows hp early (pay k q) le_rfl (charge_ok _ _ _)
    (charge_fit fun _ => qp.le)
  refine ⟨p,zp,qp,hp.lt,⟨W,w,up⟩,?_⟩
  rintro u x v xp ⟨J,j,e⟩
  exact (agree_old P D h (t:=moving (headBand k) q) rfl w.1 w.2 _ _ _ hp.lt).mp
    ((OpenBand.agreement rows hp early (pay k u) (pay_le v) _ xp).mpr
      ((top_agreement j w v).mp e))

def Unbounded (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) :=
  ∀ q, q < a H → ∀ z, z < a H → ∃ y, z < y ∧ High H A k q y

theorem unlimited (M : Ground V) (s : NoBound M.toHeadData (k+2))
    (F : Frame V (fun _ => True)) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A) :
    Unbounded M.toHeadData A k := by
  let H := M.toHeadData
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ:=σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ:=σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  exact climb P D F h law mix M.hc M.vl M.no s

#print axioms climb
#print axioms unlimited
end GapStudy.GapNext.Spines

