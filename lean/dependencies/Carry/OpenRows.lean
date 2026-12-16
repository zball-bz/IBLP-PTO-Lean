/-
Proofs adapted from BareGap/MixedRows in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Retain exact row equations for all old targets, and only up to the specified price at the full height.
-/
import Carry.BareHeight
import OneYTruth.BareGap.Read

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {W : MatrixState H r} {R : Edges H r} {B : Prices H r}

def Window (d : ℕ) (A : Raw (Tests V)) (R : Edges H r) (B : Prices H r) :=
  letI := numOrder H
  ∀ b p, b < a H ∨ p ≤ B → ∀ x, R p x b ↔
    Permitted d p ∧ x < b ∧ PTO.Fits (ofLex p).2 x ∧
      InternalHull.Request (DiagramCode.language H A 1 r) R p x b

theorem below {s : Addr H r} (top : s.target=a H) (p : Pass d A W s) :
    Window d A (edges d W) (price s) := by
  letI := numOrder H
  let R := edges d W
  have atom (j : Fin r) (q : Key 1 (Axis H)) (v : ∀ i, ValidDigit H (q i))
      (x y : Axis H) :
      R (InternalHull.Price j q) x y ↔ lookup (maskRows d W) (InternalHull.Price j q) x y :=
    and_iff_right v
  have h (m : Num V) (D₀ : InternalHull.Diagram 1 r m) (f : Tuple m (Axis H)) (b : Axis H) :
      InternalHull.Holds (DiagramCode.language H A 1 r) R D₀ f b ↔
      InternalHull.Holds (DiagramCode.language H A 1 r) (lookup (maskRows d W)) D₀ f b := by
    constructor
    · exact fun h => ⟨h.code,h.mono,h.low,fun _ _ _ _ e => (h.inner _ _ _ _ e).2,
        fun _ _ _ e => (h.ends _ _ _ e).2⟩
    intro h
    have v := TupleCode.below (H := H) (f := f) h.code
    exact ⟨h.code,h.mono,h.low,
      fun _ u _ _ e => ⟨DiagramCode.valid v u,h.inner _ _ _ _ e⟩,
      fun _ u _ e => ⟨DiagramCode.valid v u,h.ends _ _ _ e⟩⟩
  rintro b ⟨j,q⟩ cp x
  have hb := le_height H b
  by_cases v : ∀ i, ValidDigit H (q i)
  · let y := encode b j q
    refine (atom j q v x b).trans ?_
    change Live d y ∧ W y x ↔ Permitted d (InternalHull.Price j q) ∧ x < b ∧ PTO.Fits q x ∧
      InternalHull.Request (DiagramCode.language H A 1 r) R (InternalHull.Price j q) x b
    have e : key y = q := key_encode _ _ v
    have rel : price y = InternalHull.Price j q := by unfold price; rw [e];rfl
    have bound : y ≤ s := by
      rcases cp with h|h
      · exact (earlier.mpr (.inl (h.trans_eq top.symm))).le
      exact le_of_not_gt fun k => (earlier.mp k).elim
        (fun lt => (le_height H b).not_gt (top ▸ lt)) (fun a => h.not_gt (a.2.trans_eq rel))
    have eq : clause A (maskRows d W) y x ↔ x < b ∧ PTO.Fits q x ∧
        InternalHull.Request (DiagramCode.language H A 1 r) R (InternalHull.Price j q) x b := by
      unfold clause price
      rw [e]
      simp only [InternalHull.Request,Answer,h]
      rfl
    rw [← eq]
    constructor
    · rintro ⟨l,w⟩
      have c := (p y l bound x).mp w
      exact ⟨(perm_iff v c.1 (by rw [← e]; exact c.2.1)).mpr l,c⟩
    rintro ⟨l,c⟩
    have g : Live d y := (perm_iff v c.1 (by rw [← e]; exact c.2.1)).mp l
    exact ⟨g,(p y g bound x).mpr c⟩
  exact iff_of_false (fun t => v t.1)
    (fun t => v fun i z e => ((t.2.2.1.2 i z e).trans_lt t.2.1).trans_le hb)


#print axioms below
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
