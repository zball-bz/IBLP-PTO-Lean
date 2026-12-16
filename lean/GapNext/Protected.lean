import GapNext.ArbitraryRoot

/-! A root-bounded table is canonical through its bound, even at the full target.
When the bound changes, use it only on the common initial interval. -/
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


def Certificate (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) (q : Axis H)
    (W : MatrixState H (k+2)) :=
  Readable H W ∧ Pass (k+1) A W (moving (headBand k) q)

def Hit (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) (q x : Axis H) :=
  ∃ W, Certificate H A k q W ∧ edges (k+1) W (pay k q) x (a H)

def Linked (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) (q x y : Axis H) :=
  earlierEdges H A k (pay k q) x y

variable {x y q t : Axis H} {W W' : MatrixState H (k+2)}

theorem pay_lt (h : q < t) : pay k q < pay k t :=
  charge_lower (.inr ⟨rfl,Nat.lt_succ_self _,h⟩)

theorem pay_le (h : q ≤ t) : pay k q ≤ pay k t :=
  h.lt_or_eq.elim (fun l => (pay_lt l).le) (fun e => e ▸ le_rfl)

theorem extends_to (s : q ≤ t) :
    moving (headBand k) q ≤ moving (headBand k) t := by
  rcases s.lt_or_eq with l|rfl
  · exact le_of_lt (earlier.mpr (.inr ⟨rfl,price_lt.mpr (.inr ⟨rfl,l⟩)⟩))
  exact le_rfl

theorem top_agreement (u : Certificate H A k q W) (v : Certificate H A k t W') (l : q ≤ t) :
    edges (k+1) W (pay k q) x (a H) ↔ edges (k+1) W' (pay k q) x (a H) := by
  refine and_congr Iff.rfl (and_congr_right fun s => ?_)
  have e : RowRec.encode (a H) (ofLex (pay k q)).1 (ofLex (pay k q)).2 = moving (headBand k) q := by
    simp [pay,charge,headBand,RowRec.encode,place,moving]
  change W (RowRec.encode (a H) (ofLex (pay k q)).1 (ofLex (pay k q)).2) x ↔
    W' (RowRec.encode (a H) (ofLex (pay k q)).1 (ofLex (pay k q)).2) x
  rw [e] at s ⊢
  exact Endpoint.coherent u.1 v.1 u.2 v.2 s le_rfl (extends_to l) _

theorem all_old (u : Certificate H A k t W) (l : t < a H) :
    OpenBand.Window (k+1) A (edges (k+1) W) (pay k t) :=
  cost l ▸ OpenBand.below (s:=moving (headBand k) t) rfl u.2

theorem table_for (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A) (s : NoBound H (k+2)) (l : t < a H) :
    ∃ W, Certificate H A k t W := by
  obtain ⟨_,_,_,_,_,g,_,e⟩ := at_root P D h s (headBand k) (Nat.lt_succ_self _) t l
  exact ⟨_,readable_read _ _ _,e⟩

#print axioms top_agreement
#print axioms table_for
end GapStudy.GapNext.Spines

