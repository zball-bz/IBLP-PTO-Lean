import YNext.Unroll

/-! Once the clock history exists we may use its pool as an
arbitrary parameter in bounded induction. The formula defining
the clock itself used only local parameters. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


def params (Γ : Set (Y→B.U)) := Γ ∪ Set.range (fun z : B.U => fun _ : Y => z)

theorem exposed {P : Y→Prop} (p : Def B.H (params Γ) P) : BoundedDef.Def B.V Γ P := by
  apply p.forget.comp id
  rintro t (h|⟨v,rfl⟩)
  · exact .inl h
  exact BoundedDef.Term.const _

theorem available {p : Y→B.U} (a : BoundedDef.Term Γ p) : Term B.H (params Γ) p := by
  rcases a with a|⟨v,e⟩
  · exact .inl (.inl a)
  exact .inl (.inr ⟨_,(funext e).symm⟩)

theorem Game.expose (a : Game T R) (Γ : Set (Y→B.U)) :
    Knows B (params Γ) (fun _ => R) := by
  obtain ⟨v,q⟩ := a.known
  exact q (.inl (.inr ⟨v,rfl⟩))

theorem liftK {X : Type} [Nonempty X] {e : X→B.U} {F : Y×X→Table B (m+1)}
    (h : ∀ z, F z=F (z.1,Classical.arbitrary X))
    (p : Knows B Γ (fun z => F (z,Classical.arbitrary X))) :
    Knows B (up Γ e) F :=
  (funext h).symm ▸ read_comp p (Map.fst B.H _ e)

def Claim (R : Table B (m+1)) (U : Moment B (m+1)) (s : B.O) := R U s

theorem view_Claim (h : Knows B Γ F) (a : Seen B Γ t₁) (p : Object B Γ u) :
    Def B.H Γ (fun z => Claim (F z) (t₁ z) (u z)) := reading h a p

macro "game_form" : tactic => `(tactic| repeat' (first
  | inside_step
  | assumption
  | (apply liftK;exact fun _ => rfl)))

def Internal (X : B.O→Prop) := BoundedDef.Def B.V {Clock.slot B} X
def Numeric (X : B.N→Prop) := BoundedDef.Def B.V {Case.Val B} X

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
  game_form

theorem Game.internal_claim (a : Game T R) (U : Moment B (m+1)) :
    Internal (R U) :=
  a.internal fun _ p h => reading h (Seen.fixed U) p

#print axioms Game.internal_clear
end
end YNext.Inside.Language
