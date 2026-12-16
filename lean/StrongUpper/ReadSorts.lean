/- Adapted from the shared YNext/ReadSorts.lean for arbitrary old
heads with the same named carrier and no arithmetic-truth oracle. -/
import StrongUpper.ClockSolve

/-! Composable local variables of the three sorts actually used by
the recursion: old objects, arithmetic indices and ordinal labels. -/
namespace GapStudy.GapNext.StrongUpper.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

abbrev Number (B : Scene) (Γ : Set (Y→B.U)) (f : Y→B.N) := Local.Calc B.H Γ f
abbrev Object (B : Scene) (Γ : Set (Y→B.U)) (f : Y→B.O) := Eval B.H Γ (Clock.slot B) f
variable {π : Z→Y}

theorem object (q : Term B.H Γ (Clock.slot B ∘ u)) : Object B Γ u :=
  Eval.of_term Subtype.val_injective q

theorem object_const (a : B.O) : Object B Γ (fun _ => a) :=
  object (Term.const _ (.old a.property))

theorem num_const (a : B.N) : Number B Γ (fun _ => a) := Eval.constant _ _

theorem useObj (d : Object B Γ u) {P : Y×B.O→Prop}
    (h : Def B.H (up Γ (Clock.slot B)) P) : Def B.H Γ (fun z => P (z,u z)) :=
  Eval.bind d (Local.olds B.H) h

theorem exObj {P : Y→B.O→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ u : Z→B.O, Object B Δ u → Def B.H Δ (fun z => P (π z) (u z))) :
    Def B.H Γ (fun z => ∃ x, P z x) :=
  (d Prod.fst (Map.fst _ _ (Clock.slot B)) Prod.snd (object (Term.snd _ _ _))).ex (Local.olds B.H)

theorem allObj {P : Y→B.O→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ u : Z→B.O, Object B Δ u → Def B.H Δ (fun z => P (π z) (u z))) :
    Def B.H Γ (fun z => ∀ x, P z x) :=
  (d Prod.fst (Map.fst _ _ (Clock.slot B)) Prod.snd (object (Term.snd _ _ _))).all (Local.olds B.H)

theorem exNum {P : Y→B.N→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ x : Z→B.N, Number B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun z => ∃ i, P z i) :=
  (d Prod.fst (Map.fst _ _ Local.nat) Prod.snd (Eval.number _ (Term.snd _ _ _))).ex
    (Local.numbers B.H)

theorem allNum {P : Y→B.N→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ x : Z→B.N, Number B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun z => ∀ i, P z i) :=
  (d Prod.fst (Map.fst _ _ Local.nat) Prod.snd (Eval.number _ (Term.snd _ _ _))).all
    (Local.numbers B.H)

theorem makeObj (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ v : Z→B.O, Object B Δ v → Def B.H Δ (fun z => u (π z)=v z)) :
    Object B Γ u :=
  d Prod.fst (Map.fst _ _ (Clock.slot B)) Prod.snd (object (Term.snd _ _ _))

theorem makeNum (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ v : Z→B.N, Number B Δ v → Def B.H Δ (fun z => x (π z)=v z)) :
    Number B Γ x :=
  d Prod.fst (Map.fst _ _ Local.nat) Prod.snd (Eval.number _ (Term.snd _ _ _))

theorem equal (p : Object B Γ u) (q : Object B Γ v) :
    Def B.H Γ (fun y => u y=v y) := useObj q p

theorem member (p : Object B Γ u) (q : Object B Γ v) :
    Def B.H Γ (fun y => Mem B.rel (u y) (v y)) :=
  useObj p (useObj (q.fst (Clock.slot B))
    (Def.mem ((Term.snd B.H Γ _).fst _) (Term.snd B.H _ _)))

theorem pair_at (p : Object B Γ u) (q : Object B Γ v) (t : Object B Γ w) :
    Def B.H Γ (fun y => Graph.Pair B.rel (u y) (v y) (w y)) :=
  useObj p (useObj (q.fst (Clock.slot B)) (useObj ((t.fst (Clock.slot B)).fst (Clock.slot B))
    ((Local.pair (((Term.snd B.H Γ _).fst _).fst _)
      ((Term.snd B.H (up Γ (Clock.slot B)) _).fst _) (Term.snd B.H _ _)).congr
      (fun _ => (Image.pair_part B.H _ _ _).symm))))

theorem entry (p : Object B Γ u) (q : Object B Γ v) (t : Object B Γ w) :
    Def B.H Γ (fun y => Graph.Entry B.rel (u y) (v y) (w y)) :=
  useObj p (useObj (q.fst (Clock.slot B)) (useObj ((t.fst (Clock.slot B)).fst (Clock.slot B))
    ((Def.entry (((Term.snd B.H Γ _).fst _).fst _)
      ((Term.snd B.H (up Γ (Clock.slot B)) _).fst _) (Term.snd B.H _ _)).congr
      (fun _ => (Image.entry_part B.H _ _ _).symm))))

theorem numeral (p : Number B Γ x) : Object B Γ (B.number ∘ x) :=
  Eval.useNum (H:=B.H) (S:=fun z : (Y × B.O) × B.N => B.number z.2=z.1.2) (p.fst (Clock.slot B))
    ((Def.eq (Term.snd B.H _ _) ((Term.snd B.H Γ _).fst _)).congr
      (fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))

#print axioms entry
end
end GapStudy.GapNext.StrongUpper.Language
