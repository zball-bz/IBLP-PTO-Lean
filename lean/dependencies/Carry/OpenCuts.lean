/-
Proofs adapted from BareGap/Cuts and BareGap/Laws in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Use closure and agreement below only one given price. At lower targets all prices remain available.
-/
import Carry.OpenRows

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {W : MatrixState H r} {R : Edges H r} {δ : Axis H}
variable {B : Prices H r}
theorem agreement (rows : Window d A R B)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 1 r) R (a H) δ)
    (least : FirstDiff R (a H) δ) (p : Prices H r) (pool : p ≤ B) (x : Axis H) (l : x < δ) :
    R p x δ ↔ R p x (a H) := by
  letI := numOrder H
  by_contra no
  obtain ⟨q,⟨y,ly,bad⟩,minimal⟩ := least ⟨p,x,l,no⟩
  have cheap : q ≤ B := (le_of_not_gt fun h => minimal _ h ⟨x,l,no⟩ : q ≤ p).trans pool
  have ih (t : Prices H r) (b : t < q) (z : Axis H) (lz : z < δ) :
      R t z δ ↔ R t z (a H) := by
    by_contra counter
    exact minimal t b ⟨z,lz,counter⟩
  apply bad
  constructor
  · intro low
    obtain ⟨okp,_,fit,req⟩ := (rows δ q (.inl h.lt) y).mp low
    apply (rows (a H) q (.inr cheap) y).mpr
    refine ⟨okp,ly.trans h.lt,fit,?_⟩
    by_contra failed
    obtain ⟨m,D,v,bd,ok,good,sub,absent⟩ := h.negative ly fit failed
    exact absent (req m D ok v ⟨good.code,good.mono,bd,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (bd i)).mpr (good.ends j t i w)⟩ sub)
  · intro top
    obtain ⟨okp,_,fit,req⟩ := (rows (a H) q (.inr cheap) y).mp top
    refine (rows δ q (.inl h.lt) y).mpr ⟨okp,ly,fit,?_⟩
    intro m D ok v good sub
    exact req m D ok v ⟨good.code,good.mono,fun i => (good.low i).trans h.lt,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (good.low i)).mp (good.ends j t i w)⟩ sub

theorem initial (rows : Window d A R B)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 1 r) R (a H) δ)
    (least : FirstDiff R (a H) δ) (p : Prices H r) (pool : p ≤ B) (okp : Permitted d p)
    (fit : PTO.Fits (ofLex p).2 δ) : R p δ (a H) := by
  letI := numOrder H
  refine (rows (a H) p (.inr pool) δ).mpr ⟨okp,h.lt,fit,?_⟩
  intro m D ok v good sub
  obtain ⟨g,bd,w,pin⟩ := h.positive ok good
  exact ⟨g,⟨w.code,w.mono,bd,w.inner,
    fun j t i e => (agreement rows h least _ ((price_stable (mask_eq pin) fit (sub j t i e)).le.trans pool) _ (bd i)).mpr (w.ends j t i e)⟩,mask_eq pin⟩


namespace Window
variable {p q : Prices H r} {x y z : Axis H}

theorem shape (rows : Window d A R B) (yb : y < a H) (e : R p x y) :
    Permitted d p ∧ x < y ∧ PTO.Fits (ofLex p).2 x := by
  letI := numOrder H
  obtain ⟨u,l,f,_⟩ := (rows y _ (.inl yb) _).mp e
  exact ⟨u,l,f⟩

theorem weaken (rows : Window d A R B) (yb : y < a H) (e : R q x y) (l : p ≤ q)
    (ok : Permitted d p) (fit : PTO.Fits (ofLex p).2 x) : R p x y := by
  letI := numOrder H
  obtain ⟨_,a,_,h⟩ := (rows y _ (.inl yb) _).mp e
  refine (rows _ _ (.inl yb) _).mpr ⟨ok,a,fit,?_⟩
  exact fun m D k f g b => h m D k f g (fun _ _ _ s => (b _ _ _ s).trans_le l)

theorem trans (rows : Window d A R B) (yb : y < a H) (zb : z < a H) (a : R p x y) (b : R p y z) : R p x z := by
  letI := numOrder H
  obtain ⟨ok,l,f,h⟩ := (rows y _ (.inl yb) _).mp a
  obtain ⟨_,m,u,t⟩ := (rows z _ (.inl zb) _).mp b
  refine (rows _ _ (.inl zb) _).mpr ⟨ok,l.trans m,f,?_⟩
  intro n D k v good sub
  obtain ⟨w,a₀,pin⟩ := t _ D k _ good sub
  have low : InternalHull.Below D w p :=
    fun j t i d => price_stable pin u (sub j t i d)
  obtain ⟨g,b₀,q⟩ := h _ D k _ a₀ low
  refine ⟨g,b₀,?_⟩
  intro i e
  have a := pin i (e.trans l)
  exact (q i (a.trans_lt e)).trans a

end Window
#print axioms Window.trans
#print axioms initial
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
