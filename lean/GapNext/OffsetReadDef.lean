import GapNext.OffsetPages

/-! Lookup and its uniqueness guard are bounded in the terminal carrier. Quantification over numerical names remains bounded by the common omega. -/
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


variable {f' z' y' : X → C.Obj} {i' : X → Num V} {π : Y → X}

theorem all_obj {P : X → C.Obj → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → C.Obj, Term Δ (fun v => (y v).val) → Def V Δ (fun v => P (π v) (y v))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst _ C.repr) Prod.snd (Term.snd _ _)).all C.support

theorem row_def (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val))
    (y : Term Γ (fun x => (y' x).val)) :
    Def V Γ (fun v => C.Row (f' v) (i' v) (y' v)) :=
  (Def.entry f i y).congr (fun v => (C.passage.entry (f' v) (C.digits (i' v)) (y' v)).symm)

theorem one_def (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val))
    (y : Term Γ (fun x => (y' x).val)) : Def V Γ (fun v => C.One (f' v) (i' v) (y' v)) := by
  refine (C.row_def f i y).and (C.all_obj ?_)
  intro Y Δ π m a t
  exact (C.row_def (m.term f) (m.term i) t).imp
    ((Def.eq t (m.term y)).congr fun _ => Subtype.val_inj)

theorem look_def (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val))
    (y : Term Γ (fun x => (y' x).val)) : Def V Γ (fun v => C.lookup (f' v) (i' v)=y' v) := by
  have h : Def V Γ (fun v => ∃ w, C.One (f' v) (i' v) w) := by
    apply C.ex
    intro Y Δ π m a t
    exact C.one_def (m.term f) (m.term i) t
  exact ((C.one_def f i y).or (h.neg.and (C.equal (C.object y) (C.constant C.om)))).congr
    (fun _ => (C.spec _ _ _).symm)

theorem read_def (f : Term Γ (fun x => (f' x).val)) (i : C.Index Γ i') :
    C.Elem Γ (fun v => C.lookup (f' v) (i' v)) :=
  Eval.bind (i.fst C.repr) (BoundedDef.numbers C.head)
    (C.look_def (X:=(X × C.Obj) × Num V) (Γ:=up (up Γ C.repr) BoundedDef.nat) (f':=fun z => f' z.1.1) (i':=Prod.snd) (y':=fun z => z.1.2)
      ((f.fst C.repr).fst BoundedDef.nat) (Term.snd _ _) ((Term.snd _ _).fst _))

#print axioms read_def
end Port
end GapStudy.GapNext.Offset
