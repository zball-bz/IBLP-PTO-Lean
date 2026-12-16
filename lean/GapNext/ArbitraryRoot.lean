import Carry.OpenStrict
import GapNext.StandardWeak

/-! With only separate histories, every requested old root yields a finite-stage
reflection table. All such tables coincide on all old targets. -/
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


variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (s : NoBound H (k+2))

def pay (k : ℕ) (u : Axis H) := charge (k+1) (headBand k) u

theorem cost {u : Axis H} (l : u < a H) : price (moving (headBand k) u) = pay k u := by
  simp only [price,key,moving,restore,pay,charge,
    if_pos (show (headBand k).val<k+1 from Nat.lt_succ_self k)]
  congr 1
  apply congrArg toLex
  funext i
  exact if_neg l.ne

def oldTable (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) : MatrixState H (k+2) :=
  pool (k+1) A H.carrier

def earlierEdges (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) : Endpoint.Edges H (k+2) :=
  edges (k+1) (oldTable H A k)

include P D h s
theorem at_root (i : Fin (k+2)) (m : i.val < k+1) (q : Axis H) (l : q < a H) :
    Witness (k+1) A i q := by
  revert m q
  refine (wellFounded_lt (α:=Fin (k+2))).induction
    (C:=fun i => i.val < k+1 → ∀ q : Axis H, q < a H → Witness (k+1) A i q) i ?_
  intro b ih m q u
  obtain ⟨c,g,z,clk,run,anc⟩ := s b.val (by omega) q.val u
  exact ⟨c,g,z,clk,run,at_clock P D h m clk run anc
    (fun j t => ih j t (Nat.lt_trans t m))⟩

omit s in
theorem agree_old {W : MatrixState H (k+2)} {t : Addr H (k+2)} (l : t.target=a H)
    (w : Readable H W) (p : Pass (k+1) A W t)
    (q : Prices H (k+2)) (x y : Axis H) (u : y < a H) :
    edges (k+1) W q x y ↔ earlierEdges H A k q x y := by
  let j := encode y (ofLex q).1 (ofLex q).2
  refine and_congr Iff.rfl (and_congr_right fun r => ?_)
  have g : Live (k+1) j := r
  obtain ⟨f,m,e⟩ := old_table P D h (k+1) j u
  have v : j < t := earlier.mpr (.inl (u.trans_eq l.symm))
  exact (Endpoint.coherent w (readable_read _ _ _) p e g v.le le_rfl x).trans
    (pool_eq m e g x).symm

theorem read_to (q : Axis H) (l : q < a H) :
    ∃ R : Endpoint.Edges H (k+2), OpenBand.Window (k+1) A R (pay k q) ∧ Search.Query H R ∧
    (∀ δ, δ < a H → FirstDiff R (a H) δ) ∧
    ∀ p x y, y < a H → (R p x y ↔ earlierEdges H A k p x y) := by
  obtain ⟨_,_,_,_,_,g,_,e⟩ := at_root P D h s (headBand k) (Nat.lt_succ_self _) q l
  have d : Readable H (fetch (r:=k+2) (k+1) A g) := readable_read _ _ _
  exact ⟨_,cost l ▸ OpenBand.below (s:=moving (headBand k) q) rfl e,query _ d,
    fun _ m => first m d,agree_old P D h (t:=moving (headBand k) q) rfl d e⟩

#print axioms at_root
#print axioms agree_old
#print axioms read_to
end GapStudy.GapNext.Spines

