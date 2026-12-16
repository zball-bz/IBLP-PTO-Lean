import YNext.LimitedCut

/-! Vertical transfer with the additional deadline. All returning
requests retain their upper bound, including the one used in the
reverse counterexample argument. -/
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

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}

variable {H : Moment B (m+1)}


def CapGame.failing (a : CapGame T R H) : Hull.Query B where
  holds s _ h := Fault T R s h
  defined := by
    intro Y Γ x y z h _ k
    exact exposed (view_Fault T (a.expose Γ) (object (available h)) (object (available k)))

def CapGame.witness (a : CapGame T R H) : Hull.Query B where
  holds := Restore R
  defined := by
    intro Y Γ x y z h b k
    refine exposed ?_
    have hi : Object B (params Γ) x := object (available h)
    have hb : Object B (params Γ) y := object (available b)
    have hk : Object B (params Γ) z := object (available k)
    have u := a.expose Γ
    unfold Restore
    game_form


theorem CapGame.lock (a : CapGame T R H) (s : B.O) : ∃ δ, Low δ s ∧ Locked T R δ := by
  let Q : Bool→Hull.Query B := fun b => if b then a.failing else a.witness
  obtain ⟨δ,l,t,h⟩ := Hull.rich_above Q s
  exact ⟨δ,l,t,fun s v q => h true s s v v q,h false⟩



def VerticalBelow (R : Table B (m+1)) (H : Moment B (m+1))
    (δ : Hull.Gate B) (U : Moment B (m+1)) :=
  U.owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (R ((rise δ).shiftTime U) d ↔ R U s ∧ Under H d)

theorem view_VerticalBelow (q : Knows B Γ F) (δ : Hull.Gate B)
    (h : Seen B Γ t₂) (p : Seen B Γ t₁) :
    Def B.H Γ (fun y => VerticalBelow (F y) (t₂ y) δ (t₁ y)) := by
  change Def B.H Γ (fun y => (t₁ y).owner≤δ.val → ∀ s d, Linked (rise δ) m s d →
    (Claim (F y) ((rise δ).shiftTime (t₁ y)) d ↔ Claim (F y) (t₁ y) s ∧ Under (t₂ y) d))
  game_form

#print axioms CapGame.lock
end
end YNext.Inside.Language
