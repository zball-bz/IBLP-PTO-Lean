/-
Proofs adapted from BareGap/Supply, BareGap/Done and BareGap/Address in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Use one set above all finite offsets as the induction bound. At a successor only a single earlier graph is retained.
-/
import Carry.OpenOld

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


variable {S : Reglue.Horizon H} {z u : U} {x : Axis H}
variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)

theorem moving_mono {b : Fin r} {q y : Axis H} (l : q≤y) :
    moving b q ≤ moving b y := by
  rcases l.lt_or_eq with w|rfl
  · apply le_of_lt
    apply earlier.mpr
    exact .inr ⟨rfl,price_lt.mpr (.inr ⟨rfl,w⟩)⟩
  exact le_rfl

theorem smaller_cell (x : Axis H) (mx : x < γ H) (e : S.Cell z)
    (prior : ∀ y, y<x → Has d A S.last (moving (headBand k) y)) :
    ∃ u, S.Cell u ∧ PacketTower.Below V z u ∧
         ∀ y, y<x → Has d A u (moving (headBand k) y) := by
  rcases Val.Bounded.decompose H mx with none|⟨y,l,s⟩
  · exact ⟨z,e,fun _ h => h,fun y lt => False.elim (none _ lt)⟩
  have y' : Mem V y H.height := H.height_ord.1 _ (mx.trans (gamma_lt H)) _ l
  let a : Axis H := ⟨y,.inl y'⟩
  have below : a<x := l
  obtain ⟨g,m,q⟩ := prior a below
  obtain ⟨b,f,v⟩ := S.cover m
  obtain ⟨u,t,j,n⟩ := e.both f
  refine ⟨u,t,j,fun i h => ⟨g,n _ v,Pass.restrict q (moving_mono ?_)⟩⟩
  exact le_of_lt_or_eq (((s i.val).mp h).imp (fun m => m) fun e => Axis.injective e)

include P D h
theorem digits (f : Moment H k S.c) :
    ∀ x, x < γ H → Has (k+1) A S.last (moving (headBand k) x) := by
  obtain ⟨v,cv,init⟩ := initial_cell P D h f
  obtain ⟨b,cb,ma,mh⟩ := S.wide
  obtain ⟨z,cz,l,bz⟩ := cv.both cb
  by_contra no
  push Not at no
  let bad (x : Axis H) := x < γ H ∧ ¬Has (k+1) A S.last (moving (headBand k) x)
  have a : Point H {Axis.val} id := Eval.axis (.inl rfl)
  have t : Def V {Axis.val} bad :=
    (Eval.axis_lt a (Eval.constAxis _)).and (has_def P D _ (Term.const _)
      (moving_var (headBand k) a)).neg
  obtain ⟨x,⟨m,q⟩,low⟩ := least_axis t no
  obtain ⟨u,cu,e,done⟩ := smaller_cell x m cz
    (fun y w => Classical.byContradiction (fun g => low _ w ⟨w.trans m,g⟩))
  obtain ⟨a,ca,room⟩ := reserve cu (e _ (bz _ mh)) (e _ (bz _ ma))
  apply q
  apply room.build P D h ca
  intro j v p
  rcases advance_line p with early|early|⟨x,w,rfl⟩
  · exact ((init j v (.inl early)).lift l).lift e
  · exact ((init j v (.inr early)).lift l).lift e
  exact done x w

theorem arrived (f : Moment H k S.c) :
    ∀ t, Live (k+1) t → t < moving (headBand k) (γ H) → Has (k+1) A S.last t := by
  obtain ⟨b,m,u⟩ := initial_cell P D h f
  intro t e lt
  rcases advance_line lt with early|early|⟨x,w,rfl⟩
  · exact (u t e (.inl early)).lift m.sub
  · exact (u t e (.inr early)).lift m.sub
  exact digits P D h f x w

#print axioms digits
#print axioms arrived
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
