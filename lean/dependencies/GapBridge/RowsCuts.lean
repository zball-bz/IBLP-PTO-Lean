import GapBridge.RowsFirst
import OneYTruth.Gap.HullListings

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneCuts.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}


variable {T : Fin 1 → U} {R : Edges H k} {δ : Axis H}
    {N : Num V} {G : PacketTower.Data H (k+1) N} {o : U}

theorem agreement (rows : Restricted H n A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A (k+2) 1) R (a H) δ)
    (first : FirstDiff R (a H) δ) (p : Prices H k) (x : Axis H) (l : x < δ) :
    R p x δ ↔ R p x (a H) := by
  letI := numOrder H
  by_contra no
  obtain ⟨q,⟨y,ly,bad⟩,minimal⟩ := first ⟨p,x,l,no⟩
  have ih (t : Prices H k) (b : t < q) (z : Axis H) (lz : z < δ) :
      R t z δ ↔ R t z (a H) := by
    by_contra counter
    exact minimal t b ⟨z,lz,counter⟩
  apply bad
  constructor
  · intro low
    obtain ⟨okp,_,fit,req⟩ := (rows δ h.lt.le q y).mp low
    apply (rows (a H) le_rfl q y).mpr
    refine ⟨okp,ly.trans h.lt,fit,?_⟩
    by_contra failed
    obtain ⟨m,D,v,bd,ok,good,sub,absent⟩ := h.negative ly fit failed
    exact absent (req m D ok v ⟨good.code,good.mono,bd,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (bd i)).mpr (good.ends j t i w)⟩ sub)
  · intro top
    obtain ⟨okp,_,fit,req⟩ := (rows (a H) le_rfl q y).mp top
    refine (rows δ h.lt.le q y).mpr ⟨okp,ly,fit,?_⟩
    intro m D ok v good sub
    exact req m D ok v ⟨good.code,good.mono,fun i => (good.low i).trans h.lt,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (good.low i)).mp (good.ends j t i w)⟩ sub

theorem initial (rows : Restricted H n A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A (k+2) 1) R (a H) δ)
    (first : FirstDiff R (a H) δ) (p : Prices H k) (okp : Allowed n p)
    (fit : PTO.Fits (ofLex p).2 δ) : R p δ (a H) := by
  letI := numOrder H
  refine (rows (a H) le_rfl p δ).mpr ⟨okp,h.lt,fit,?_⟩
  intro m D ok v good _
  obtain ⟨g,bd,w,pin⟩ := h.positive ok good
  exact ⟨g,⟨w.code,w.mono,bd,w.inner,
    fun j t i e => (agreement rows h first _ _ (bd i)).mpr (w.ends j t i e)⟩,mask_eq pin⟩


theorem starts (L : Schedule G n o) (rep : Represents H A T R)
    (rows : Restricted H n A R) (P : Enumeration.Projections V)
    (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    (chains : letI := numOrder H
      ∀ z, z < a H → Nonempty (HullClosure.Chain H (DiagramCode.Coded A) R z)) :
    ∃ u b, γ H < u ∧ u < b ∧ b < a H ∧
      ∀ p, Allowed n p → PTO.Fits (ofLex p).2 u → R p u b := by
  letI := numOrder H
  obtain ⟨C⟩ := chains _ (gamma_lt H)
  obtain ⟨u,gu,hu⟩ := C.cut A P no
  obtain ⟨K⟩ := chains u hu.lt
  obtain ⟨b,ub,hb⟩ := K.cut A P no
  have fu := first_diff L rep rows hu.lt
  have fb := first_diff L rep rows hb.lt
  exact ⟨u,b,gu,ub,hb.lt,fun p ok fit => (agreement rows hb fb _ _ ub).mpr
    (initial rows hu fu p ok fit)⟩

#print axioms starts
end OmegaY.PTO.Gap.Thin.ParameterRows
