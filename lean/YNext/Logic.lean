import YNext.EncodeTime

/-! Introduction rules with transparent product contexts. All of
the metatheoretic binders below quantify over displayed data. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

open scoped YNext.Inside.Case

theorem everyN {P : Y→B.N→Prop}
    (h : Def B.H (up Γ Local.nat) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∀ i, P y i) := h.all (Local.numbers B.H)

theorem someN {P : Y→B.N→Prop}
    (h : Def B.H (up Γ Local.nat) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∃ i, P y i) := h.ex (Local.numbers B.H)

theorem everyO {P : Y→B.O→Prop}
    (h : Def B.H (up Γ (Clock.slot B)) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∀ i, P y i) := h.all (Local.olds B.H)

theorem someO {P : Y→B.O→Prop}
    (h : Def B.H (up Γ (Clock.slot B)) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∃ i, P y i) := h.ex (Local.olds B.H)

theorem everyA {P : Y→Ord B→Prop}
    (h : Def B.H (up Γ Canonical.Axis.val) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∀ i, P y i) := by
  obtain ⟨_,r⟩ := RowMatrix.digit_bound B.H
  exact h.all (Local.axes _ r)

theorem someA {P : Y→Ord B→Prop}
    (h : Def B.H (up Γ Canonical.Axis.val) (fun z => P z.1 z.2)) :
    Def B.H Γ (fun y => ∃ i, P y i) := by
  obtain ⟨_,r⟩ := RowMatrix.digit_bound B.H
  exact h.ex (Local.axes _ r)

theorem hereN (B : Case n) (Γ : Set (Y→B.U)) :
    Number B (up Γ Local.nat) Prod.snd := Eval.number _ (Term.snd _ _ _)
theorem hereO (B : Case n) (Γ : Set (Y→B.U)) :
    Object B (up Γ (Clock.slot B)) Prod.snd := object (Term.snd _ _ _)
theorem hereA (B : Case n) (Γ : Set (Y→B.U)) :
    Place B (up Γ Canonical.Axis.val) Prod.snd := Eval.axis (Term.snd _ _ _)

variable {W : Type} [Nonempty W] {e : W→B.U}

theorem liftN {x : Y×W→B.N} (h : ∀ z, x z=x (z.1,Classical.arbitrary W))
    (p : Number B Γ (fun z => x (z,Classical.arbitrary W))) : Number B (up Γ e) x := by
  exact (show x=(fun z => x (z.1,Classical.arbitrary W)) from funext h).symm ▸ p.fst e

theorem liftO {x : Y×W→B.O} (h : ∀ z, x z=x (z.1,Classical.arbitrary W))
    (p : Object B Γ (fun z => x (z,Classical.arbitrary W))) : Object B (up Γ e) x :=
  (show x=(fun z => x (z.1,Classical.arbitrary W)) from funext h).symm ▸ p.fst e

theorem liftA {x : Y×W→Ord B} (h : ∀ z, x z=x (z.1,Classical.arbitrary W))
    (p : Place B Γ (fun z => x (z,Classical.arbitrary W))) : Place B (up Γ e) x :=
  (show x=(fun z => x (z.1,Classical.arbitrary W)) from funext h).symm ▸ p.fst e

theorem liftM {x : Y×W→Moment B m} (h : ∀ z, x z=x (z.1,Classical.arbitrary W))
    (p : Seen B Γ (fun z => x (z,Classical.arbitrary W))) : Seen B (up Γ e) x := by
  have z := p.comp (Map.fst B.H Γ e)
  exact (show x=(fun z => x (z.1,Classical.arbitrary W)) from funext h).symm ▸ z

instance old_exists (B : Case n) : Nonempty B.O := ⟨B.ω⟩
instance ord_exists (B : Case n) : Nonempty (Ord B) := ⟨brim B⟩

theorem Nlt (p : Number B Γ x) (q : Number B Γ y) :
    Def B.H Γ (fun w => x w<y w) := named_rel p q lessIndex

theorem Nle (p : Number B Γ x) (q : Number B Γ y) :
    Def B.H Γ (fun w => x w≤y w) := (Nlt q p).neg.congr (fun _ => not_lt)

theorem Ale (p : Place B Γ a) (q : Place B Γ b) :
    Def B.H Γ (fun w => a w≤b w) := (Eval.axis_lt q p).neg.congr (fun _ => not_lt)

theorem Nne (p : Number B Γ x) (q : Number B Γ y) :
    Def B.H Γ (fun w => x w≠y w) := (Eval.num_eq p q).neg

theorem One (p : Object B Γ u) (q : Object B Γ v) :
    Def B.H Γ (fun w => u w≠v w) := (equal p q).neg

theorem Ane (p : Place B Γ a) (q : Place B Γ b) :
    Def B.H Γ (fun w => a w≠b w) := (Eval.axis_eq p q).neg

theorem num_at (p : Number B Γ x) :
    Object B Γ (fun z => B.number (x z)) := numeral p

theorem Nnext (p : Number B Γ x) : Number B Γ (fun z => B.raw.S (x z)) := by
  refine makeNum ?_
  intro Z Δ π q v h
  exact (named_rel (p.comp _ q) h Raw.succIndex).congr
    (fun _ => (B.raw.succ_graph _ _).trans eq_comm)

#print axioms everyO
end
end YNext.Inside.Language
