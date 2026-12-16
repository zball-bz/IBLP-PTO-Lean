import StrongUpper.Quantifiers

/-! Numbers retain their old interpretations on the inner head.
A family is an extensionally identified predicate on its reals
defined by a finite list of ordinal recursions. -/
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
variable {V : Channel B} {P Q : Claim B}
    {f g : B.O→B.O} {p q : B.O→B.N} {u₀ v₀ : B.O→B.R}
open ThreeSort

def Presented (B : Scene) (P : B.R→Prop) := Actual (P ∘ B.name)

theorem emptyFamily (B : Scene) : Presented B (fun _ => False) :=
  Relative.atom (P:=fun _ => False) (fun _ _ _ _ => Def.constProp B.H False)

def model (B : Scene) : ThreeSort.Model where
  N := B.N
  R := B.R
  F := {f : B.R→Prop // Presented B f}
  num := B.numberInhabited
  real := ⟨⟨B.ω,fun _ => id⟩⟩
  fam := ⟨⟨_,emptyFamily B⟩⟩
  pred := Eliminate.relation B.H
  lower := B.bit
  upper := fun x a => a.val x
  real_ext := B.ext
  fam_ext := fun {_ _} e => Subtype.ext (funext fun _ => propext (e _))

theorem reals (B : Scene) : Arithmetic.Reals (model B)=Joint.Old.sets B.H := by
  funext X
  apply propext
  exact ⟨fun ⟨x,t⟩ => ⟨x.val,x.property,t⟩,fun ⟨x,u,t⟩ => ⟨⟨x,u⟩,t⟩⟩

theorem numeric (B : Scene) : Arithmetic.Numeric (model B) := by
  unfold Arithmetic.Numeric
  rw [reals]
  exact Joint.Old.arithmetic B.H

theorem Presented.call {P : B.R→Prop} (h : Presented B P) (r : RealName u₀) :
    Relative (B:=B) (fun _ z => P (u₀ z)) := by
  have k : Relative (B:=B) (fun _ z => P (B.name z)) := h
  exact (k.pull (f:=fun z => (u₀ z).val) r).congr fun _ _ => by simp

theorem Actual.asFamily {P : B.R→Prop} (h : Actual (P ∘ B.name)) :
    ∃ F : (model B).F, ∀ x, (model B).upper x F ↔ P x :=
  ⟨⟨_,h⟩,fun _ => Iff.rfl⟩

theorem Actual.asReal {P : B.N→Prop} (h : Actual (P ∘ B.decode)) :
    ∃ x : B.R, ∀ i, B.bit i x ↔ P i := by
  obtain ⟨d,m,t⟩ := h.trace
  exact ⟨⟨d,m⟩,fun i => (t _).trans (by rw [comp_apply,Scene.decode_eq])⟩

def interpret (B : Scene) (n : ℕ→B.N) (r : ℕ→B.R) (f : ℕ→B.R→Prop) : Low → Prop
  | .eq i j => n i=n j
  | .rel k i j => Eliminate.relation B.H k (n i) (n j)
  | .mem i j => B.bit (n i) (r j)
  | .elem i j => f j (r i)
  | .neg p => ¬interpret B n r f p
  | .and p q => interpret B n r f p ∧ interpret B n r f q
  | .all .num p => ∀ i, interpret B (ThreeSort.cons n i) r f p
  | .all .real p => ∀ x, interpret B n (ThreeSort.cons r x) f p

theorem interpret_iff (p : Low) (ρ : ThreeSort.Env (model B)) :
    interpret B ρ.n ρ.r (fun i => (ρ.f i).val) p ↔ p.eval ρ := by
  induction p generalizing ρ with
  | eq | rel | mem | elem => rfl
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k _ ih =>
    cases k with
    | num => exact forall_congr' fun x => ih (ρ.bind .num x)
    | real => exact forall_congr' fun x => ih (ρ.bind .real x)

#print axioms numeric
#print axioms Actual.asReal
end
end GapStudy.GapNext.StrongUpper
