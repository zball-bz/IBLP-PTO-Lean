/-
Proofs adapted from BareGap/Supply in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The smaller bands are available in one stage. The last band is advanced separately and uses no supply for an unbounded digit.
-/
import Carry.OpenMoment

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


variable {S : Reglue.Horizon H} {z u : U}
variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)

include P D h in
theorem prior (e : ∀ i<k, Piece V H.height H.carrier H.omega z (i+1)) :
    ∀ b : Fin (k+2), b < headBand k → ∀ y : Axis H, y < a H →
      Has (k+1) A z (moving b y) := by
  have both (b : Fin (k+2)) (l : b.val < k) (y : Axis H) (low : y < a H) :
      Witness (k+1) A b y ∧ Has (k+1) A z (moving b y) := by
    revert l y
    refine (wellFounded_lt (α:=Fin (k+2))).induction
      (C:=fun r => r.val < k → ∀ y : Axis H, y < a H →
        Witness (k+1) A r y ∧ Has (k+1) A z (moving r y)) b ?_
    intro b ih m y l
    obtain ⟨c,g,z',w,run,anc,sub⟩ := e _ m _ l
    have p := at_clock (b:=b) (d:=k+1) (q:=y) P D h (by omega) w run anc
      (fun j n a b => (ih j n (Nat.lt_trans n m) a b).1)
    exact ⟨⟨_,_,_,w,run,p⟩,p.lift sub⟩
  exact fun b l y u => (both b l y u).2

def Initial (A : Raw (Tests V)) (k : ℕ) (z : U) :=
  ∀ t : Addr H (k+2), Live (k+1) t → t.target<a H ∨ t.band<headBand k →
      Has (k+1) A z t

theorem Initial.lift (s : Initial (H:=H) A k z) (l : PacketTower.Below V z u) :
    Initial (H:=H) A k u := fun t v e => (s t v e).lift l

include P D h in
theorem initial_cell (f : Moment H k S.c) : ∃ b, S.Cell b ∧ Initial (H:=H) A k b := by
  obtain ⟨b,β,e⟩ := first_book f
  obtain ⟨p,u,m,_⟩ := S.wide
  obtain ⟨v,l,w,g⟩ := β.both u
  refine ⟨v,l,fun t live a => ?_⟩
  rcases (le_height H t.target).lt_or_eq with lo|eq
  · exact (old_table P D h _ t lo).lift (fun _ j => g _ (u.trans _ m _ j))
  have small := a.resolve_left eq.not_lt
  have bound : t.band.val<k := small
  have tiny := (live.resolve_right (fun q => (by omega : t.band.val<k+1).not_ge q.1)).2
  have label := prior P D h e t.band small _ (tiny.trans_eq eq)
  exact (as_moving eq).symm ▸ label.lift w

theorem advance_line {t : Addr H (k+2)} {x : Axis H}
    (e : t < moving (headBand k) x) :
    t.target < a H ∨ t.band<headBand k ∨ ∃ v : Axis H,
      v<x ∧ t=moving (headBand k) v := by
  rcases earlier.mp e with b|⟨a,u⟩
  · exact .inl b
  rcases price_lt.mp u with h|⟨l,m⟩
  · exact .inr (.inl h)
  have t' := as_moving (s:=t) a
  rw [l] at t'
  exact .inr (.inr ⟨_,m,t'⟩)

#print axioms initial_cell
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
