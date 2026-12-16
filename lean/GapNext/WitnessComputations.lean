import GapNext.WitnessTransfer

/-! All numerical operations used by the labels are bounded definitions over the old head. Their relational tests were already available in the weak-recursion interpretation. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace SetCut
variable {blocks : ℕ} (C : SetCut V blocks)


abbrev Index (C : SetCut V blocks) (Γ : Set (X → U)) (x : X → Num V) := Calc C.head Γ x
abbrev repr (C : SetCut V blocks) (x : C.Obj) := x.val
abbrev Elem (C : SetCut V blocks) (Γ : Set (X → U)) (x : X → C.Obj) := Eval V Γ C.repr x

theorem support (v : U) : Mem V v C.carrier ↔ ∃ x, C.repr x=v := by
  rw [←C.covered]
  exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.property⟩

theorem ex {P : X → C.Obj → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → C.Obj, Term Δ (fun v => (y v).val) → Def V Δ (fun v => P (π v) (y v))) :
    Def V Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst _ C.repr) Prod.snd (Term.snd _ _)).ex C.support

include C in
theorem every {P : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Num V, Term Δ (fun v => (y v).val) → Def V Δ (fun v => P (π v) (y v))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst _ BoundedDef.nat) Prod.snd (Term.snd _ _)).all (BoundedDef.numbers C.head)

variable {x' y' : X → Num V} (R : Raw C.outside)

theorem compare (i : ℕ) (a : C.Index Γ x') (b : C.Index Γ y') :
    Def V Γ (fun v => C.outside i (x' v) (y' v)) :=
  Eval.useNum (H:=C.head) a (Eval.useNum (H:=C.head) (b.fst BoundedDef.nat)
    (Joint.tests C.head i (x:=fun z => z.1.2) (y:=Prod.snd)
      ((Term.snd Γ BoundedDef.nat).fst BoundedDef.nat) (Term.snd _ _)))

theorem calculate (i : ℕ) {F : Num V → Num V}
    (q : ∀ x y, C.outside i x y ↔ y=F x) (a : C.Index Γ x') :
    C.Index Γ (fun v => F (x' v)) :=
  (C.compare i (a.fst BoundedDef.nat) (Eval.number C.head (Term.snd Γ BoundedDef.nat))).congr
    (fun _ => (q _ _).trans eq_comm)

theorem left (a : C.Index Γ x') : C.Index Γ (fun v => R.left (x' v)) :=
  C.calculate _ R.fst_graph a

theorem right (a : C.Index Γ x') : C.Index Γ (fun v => R.right (x' v)) :=
  C.calculate _ R.snd_graph a

theorem successor (a : C.Index Γ x') : C.Index Γ (fun v => R.S (x' v)) :=
  C.calculate _ R.succ_graph a

theorem pair (a : C.Index Γ x') (b : C.Index Γ y') :
    C.Index Γ (fun v => R.pair (x' v) (y' v)) := by
  have v : C.Index (up Γ BoundedDef.nat) Prod.snd := Eval.number _ (Term.snd _ _)
  have h := (Eval.num_eq (H:=C.head) (C.left R v) (a.fst BoundedDef.nat)).and
    (Eval.num_eq (H:=C.head) (C.right R v) (b.fst BoundedDef.nat))
  refine h.congr ?_
  intro t
  change (R.left t.2=x' t.1 ∧ R.right t.2=y' t.1) ↔ R.pair (x' t.1) (y' t.1)=t.2
  exact ⟨fun ⟨u,v⟩ => by rw [←u,←v,R.pair_unpair],
    fun e => by rw [←e,R.left_pair,R.right_pair];exact ⟨rfl,rfl⟩⟩

theorem digit (a : C.Index Γ x') : C.Elem Γ (fun v => C.digits (x' v)) := by
  exact (Eval.useNum (H:=C.head) (a.fst C.repr) (Def.eq (Term.snd _ BoundedDef.nat)
    ((Term.snd Γ C.repr).fst BoundedDef.nat))).congr (fun _ => ⟨fun e => Subtype.ext e,fun e => congrArg C.repr e⟩)

#print axioms pair
end SetCut
end GapStudy.GapNext.Ceiling
