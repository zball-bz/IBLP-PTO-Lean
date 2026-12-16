import GapNext.OffsetComputations

/-! The same bounded definitions work at arbitrary internal input indices. Tuple length is the fixed external width of the finite formula list. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)


open Checker
variable (R : Raw C.outside) {i' j' : X → Num V} {σ : ℕ → X → Num V}

theorem tuple_calc (a : ∀ i, C.Index Γ (σ i)) (k : ℕ) :
    C.Index Γ (fun v => tuple R k (fun i => σ i v)) := by
  induction k generalizing σ with
  | zero => exact Eval.constant C.head _
  | succ k ih =>
    exact C.pair R (a _) (ih (σ:=fun i => σ (i+1)) (fun _ => a _))

theorem coord_calc (a : C.Index Γ i') (i : ℕ) :
    C.Index Γ (fun v => coord R (i' v) i) := by
  induction i generalizing i' with
  | zero => exact C.left R a
  | succ i ih => exact ih (C.right R a)

theorem numer_calc (a : C.Index Γ i') : C.Index Γ (fun v => numer R (i' v)) :=
  C.successor R (C.pair R (Eval.constant C.head _) a)

theorem fresh_calc (S : Schema) (p : Formula) (a : C.Index Γ i') :
    C.Index Γ (fun v => S.fresh R p (coord R (i' v))) :=
  C.successor R (C.pair R (Eval.constant C.head _)
    (C.tuple_calc R (σ:=fun i v => coord R (i' v) i) (fun _ => C.coord_calc R a _) _))

theorem loc_calc (S : Schema) (p : Formula) (a : C.Index Γ i') :
    C.Index Γ (fun v => S.loc R p (coord R (i' v))) :=
  C.pair R (Eval.constant C.head _)
    (C.pair R (Eval.constant C.head _)
      (C.tuple_calc R (σ:=fun i v => coord R (i' v) i) (fun _ => C.coord_calc R a _) _))

theorem eq_calc (a : C.Index Γ i') (b : C.Index Γ j') :
    C.Index Γ (fun v => eqLoc R (i' v) (j' v)) :=
  C.pair R (Eval.constant C.head _) (C.pair R a b)

theorem rel_calc (a : C.Index Γ i') (b : C.Index Γ j') (k : ℕ) :
    C.Index Γ (fun v => relLoc R (Numeric.num R k) (i' v) (j' v)) :=
  C.pair R (Eval.constant C.head _) (C.pair R (Eval.constant C.head _) (C.pair R a b))

theorem bit_read (a : C.Index Γ i') (b : C.Index Γ j') :
    Def V Γ (fun v => bits R (i' v) (j' v)) :=
  (C.compare Raw.lookupIndex (C.pair R a b) (Eval.constant C.head (R.S R.zero))).congr
    (fun _ => (R.lookup_graph _ _).trans eq_comm)

theorem object {f : X → C.Obj} (t : Term Γ (fun v => (f v).val)) : C.Elem Γ f :=
  Eval.of_term Subtype.val_injective t

theorem constant (z : C.Obj) : C.Elem Γ (fun _ => z) :=
  C.object (Term.const _)

theorem equal {f g : X → C.Obj} (a : C.Elem Γ f) (b : C.Elem Γ g) :
    Def V Γ (fun v => f v=g v) := Eval.bind b C.support a

#print axioms fresh_calc
#print axioms equal
end Port
end GapStudy.GapNext.Offset
