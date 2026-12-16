/-
Proofs adapted from BareGap/Cap and BareGap/Supply in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
All lower rows are checked in one bounded search domain. The remaining stage is a single bounded definition in the outer model.
-/
import Carry.OpenFinite

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


variable {W : MatrixState H r} {t : Addr H r}

def added (d : ℕ) (A : Raw (Tests V)) (t : Addr H r) (W : MatrixState H r) :
    MatrixState H r := fun s x =>
  (s=t ∧ clause A (maskRows d W) s x) ∨ (s≠t ∧ W s x)

theorem full_up_to (p : ∀ s, Live d s → s<t → ∀ x, W s x ↔ clause A (maskRows d W) s x) :
    Pass d A (added d A t W) t := by
  intro s v h x
  have eq : Agree (maskRows d (added d A t W)) (maskRows d W) s := by
    apply agree
    intro b _ bs y
    simp [added,(bs.trans_le h).ne]
  rw [eq.equiv]
  rcases h.lt_or_eq with l|rfl
  · simpa [added,l.ne] using p s v l x
  simp [added]

theorem readable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (w : Readable H W) (d : ℕ) (t : Addr H r) :
    Readable H (added d A t W) := by
  intro X Γ Y Δ π m s x v e
  have test := v.eq (Var.const t)
  exact (test.and (clause_small P D (mask_knows (w := fun _ : Y => W) (Γ := Δ)
    d (@w Y Δ)) v e)).or (test.neg.and (w _ m v e))

theorem omega_rows (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A) (s : OmegaCut H k) :
    ∃ R : Edges H (k+2), Window (k+1) A R (fee H k) ∧ Search.Query H R ∧
      ∀ δ, δ < a H → FirstDiff R (a H) δ := by
  obtain ⟨S,v⟩ := s
  let b := moving (headBand k) (γ H)
  let W := pool (H:=H) (r:=k+2) (k+1) A S.last
  have p : Pass (k+1) A (added (k+1) A b W) b :=
    full_up_to fun t l u x => (arrived P D h v t l u).step l x
  have w : Readable H W := pool_readable P D (k+1) S.last
  have read : Readable H (added (k+1) A b W) := readable P D w (k+1) b
  exact ⟨_,fee_eq H k ▸ below rfl p,query _ read,fun _ m => first m read⟩

#print axioms omega_rows
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
