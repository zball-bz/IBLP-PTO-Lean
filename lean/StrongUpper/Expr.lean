import StrongUpper.TightReplace

/-! The old universe with finitely many additional unary predicates.
Quantification in a formula extends its parameter by an arbitrary
definable relation. Thus the only clauses needing Skolem witnesses
are the existential nodes. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

abbrev Table (B : Scene) (m : ℕ) := Fin m → B.O → Prop
abbrev allOld (B : Scene) : B.O → Prop := fun _ => True

theorem plain_true (B : Scene) : Unary B (allOld B) :=
  fun _ _ _ _ => Def.constProp B.H True

theorem member_in (a : B.O) : Unary B (fun t => Mem B.rel t a) :=
  fun _ _ _ t => member t (object_const _)

def Known (B : Scene) (Γ : Set (Y → B.U)) (T : Y → Table B m) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z → B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
    ∀ i : Fin m, ∀ x : Z→B.O, Object B Δ x → Def B.H Δ (fun z => T (π z) i (x z))

theorem Known.comp {T : Y → Table B m} (d : Known B Γ T) (k : Map B.H Δ Γ π) :
    Known B Δ (T ∘ π) := fun _ _ _ e => d _ (k.trans e)

inductive Expr (B : Scene) (m : ℕ) where
  | atom (p : B.O→Prop) (e : Unary B p)
  | ask (i : Fin m)
  | neg (p : Expr B m)
  | both (p q : Expr B m)
  | over (T : B.O→B.O→Prop) (d : Relation B T) (p : Expr B m)

namespace Expr
def read (C : B.O→Prop) (R : Table B m) (x : B.O) : Expr B m → Prop
  | .atom p _ => p x
  | .ask i => R i x
  | .neg p => ¬read C R x p
  | .both p q => read C R x p ∧ read C R x q
  | .over T _ p => ∃ y, C y ∧ T x y ∧ read C R y p

abbrev eval (R : Table B m) (x : B.O) (p : Expr B m) := p.read (allOld B) R x

theorem known {C : B.O→Prop} (p : Expr B m) (c0 : Unary B C)
    {T : Y → Table B m} (d : Known B Γ T) (v0 : Object B Γ x) :
    Def B.H Γ (fun y => p.read C (T y) (x y)) := by
  induction p generalizing Y with
  | atom _ e => exact e _ v0
  | ask i => exact d _ (Map.refl _ _) i _ v0
  | neg _ ih => exact (ih d v0).neg
  | both _ _ ih jh => exact (ih d v0).and (jh d v0)
  | over T e p ih =>
    refine exObj ?_
    intro Z Δ π k y h
    exact (c0 _ h).and ((e _ _ (v0.comp _ k) h).and (ih (d.comp k) h))

theorem agree {C : B.O→Prop} {R S : Table B m} (p : Expr B m)
    (h : ∀ i u, C u → (R i u ↔ S i u)) (z : C a) :
    p.read C R a ↔ p.read C S a := by
  induction p generalizing a with
  | atom => rfl
  | ask i => exact h i _ z
  | neg _ ih => exact not_congr (ih z)
  | both _ _ ih jh => exact and_congr (ih z) (jh z)
  | over T e p ih =>
    exact exists_congr fun _ => and_congr_right fun t => and_congr Iff.rfl (ih t)

def rename (f : Fin m → Fin n) : Expr B m → Expr B n
  | .atom p d => .atom p d
  | .ask i => .ask (f i)
  | .neg p => .neg (p.rename f)
  | .both p q => .both (p.rename f) (q.rename f)
  | .over T d p => .over T d (p.rename f)

theorem renamed (p : Expr B m) (f : Fin m → Fin n) (R : Table B n) (a : B.O) :
    (p.rename f).eval R a ↔ p.eval (fun i => R (f i)) a := by
  induction p generalizing a with
  | atom | ask => rfl
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | over T d p ih =>
    exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (ih _))
end Expr
#print axioms Expr.known
#print axioms Expr.agree
end
end GapStudy.GapNext.StrongUpper
