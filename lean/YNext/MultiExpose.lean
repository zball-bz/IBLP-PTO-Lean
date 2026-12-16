import YNext.MultiUnroll

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

theorem Game.expose (a : Game T R) (Γ : Set (Y→B.U)) :
    Knows B (params Γ) (fun _ => R) := by
  obtain ⟨v,q⟩ := a.known
  exact q (.inl (.inr ⟨v,rfl⟩))


def Internal (X : B.O→Prop) := BoundedDef.Def B.V {Clock.slot B} X
def Numeric (X : B.N→Prop) := BoundedDef.Def B.V {Case.Val B} X

omit [Dimension B] in
theorem Internal.use {X : B.O→Prop} (d : Internal X) (q : Object B Γ u) :
    BoundedDef.Def B.V Γ (fun y => X (u y)) := by
  refine BoundedDef.Eval.bind q.forget (Local.olds B.H).2 (S:=fun z => X z.2) ?_
  exact BoundedDef.Def.comp d Prod.snd (by rintro _ rfl;exact BoundedDef.Term.snd _ _)

theorem Game.internal (a : Game T R) {X : B.O→Prop} 
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (u : Y→B.O), Object B Γ u →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun z => X (u z))) :
    Internal X :=
  exposed (d id (object (available (.inl rfl))) (a.expose _))

theorem Game.numeric (a : Game T R) {X : B.N→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (u : Y→B.N), Number B Γ u →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun z => X (u z))) :
    Numeric X :=
  exposed (d id (Eval.number _ (available (.inl rfl))) (a.expose _))

theorem Game.internal_clear (a : Game T R) : Internal (Clear T R) := by
  apply a.internal
  intros
  vector_game

theorem Game.internal_claim (a : Game T R) (U : Moment B (m+1)) :
    Internal (R U) :=
  a.internal fun _ p h => reading h (Seen.fixed U) p

#print axioms Game.internal_clear
end
end YNext.Inside.Language.Multi
