import YNext.GameStored

/-! Induction in clock order inside an arbitrary input model. The
parameters of the game enter only through its already built table. -/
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
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

variable {δ : Hull.Gate B} {a b c : Ord B}


theorem Game.earlier (z : Game T R) {P : Moment B (m+1)→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (t : Y→Moment B (m+1)), Seen B Γ t →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun y => P (t y)))
    (step : ∀ U, (∀ V, V<U → P V) → P U) : ∀ U, P U := by
  let Q := fun j : Clock.Tick B (Moment.count (m+1)) => ∀ U, Moment.time U=j → P U
  have f : ∀ i, BoundedDef.Def B.V {Clock.mark B} (fun y => Q (i,y)) := by
    intro i
    refine exposed (Clock.allMoment ?_)
    intro Y Γ π h t v
    have e : Term B.H (params {Clock.mark B}) (Clock.mark B) := available (.inl rfl)
    exact (v.matches i (o:=π) (h.term e)).imp (d t v (read_comp (z.expose _) h))
  have a : ∀ j, Q j := by
    apply Clock.induct Q f
    intro j ih U b
    exact step U (fun V k => ih _ (b ▸ Moment.strict k) V rfl)
  exact fun U => a _ _ rfl

def Vertical (R : Table B (m+1)) (δ : Hull.Gate B) (U : Moment B (m+1)) :=
  U.owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (R U s ↔ R ((rise δ).shiftTime U) d)

theorem view_Vertical (q : Knows B Γ F) (δ : Hull.Gate B) (p : Seen B Γ t₁) :
    Def B.H Γ (fun y => Vertical (F y) δ (t₁ y)) := by
  change Def B.H Γ (fun y => (t₁ y).owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (Claim (F y) (t₁ y) s ↔ Claim (F y) ((rise δ).shiftTime (t₁ y)) d))
  game_form

#print axioms Game.earlier
#print axioms view_Vertical
end
end YNext.Inside.Language
