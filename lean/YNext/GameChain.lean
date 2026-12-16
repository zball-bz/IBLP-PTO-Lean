import YNext.GameCold

/-! A common way to read internally finite chains of paired rows.
It covers both a growing native family and the opening of an
entire sealed stair. -/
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

variable {n₀ p₀ q₀ : B.N}


structure ChainMarks (δ : Hull.Gate B) (m : ℕ) (s : B.O) (x i : B.N) (d : B.O) : Prop where
  sheet_eq : sheet d=chain B.A (sheet s) x i
  carry : Carries m s d
  fresh : ∀ j, j< i → listed d (nxt B.A (sheet s)+j) ∧
    stamp m d (nxt B.A (sheet s)+j)=placeAt δ m s (pivot B.A (laterRow B.A (sheet s) x j))

theorem view_ChainMarks (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u)
    (p : Number B Γ x) (q : Number B Γ y) (k : Object B Γ v) :
    Def B.H Γ (fun z => ChainMarks δ m (u z) (x z) (y z) (v z)) := by
  have t : Def B.H Γ (fun z => sheet (v z)=chain B.A (sheet (u z)) (x z) (y z) ∧
      Carries m (u z) (v z) ∧ ∀ j, j<y z → listed (v z) (nxt B.A (sheet (u z))+j) ∧
        stamp m (v z) (nxt B.A (sheet (u z))+j)=
          placeAt δ m (u z) (pivot B.A (laterRow B.A (sheet (u z)) (x z) j))) := by
    inside_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun p => ⟨p.sheet_eq,p.carry,p.fresh⟩⟩

theorem chain_zero_marks (δ : Hull.Gate B) (s : B.O) (r : B.N) (m : ℕ) :
    ChainMarks δ m s r 0 s :=
  ⟨(chain_zero B.A (sheet s) r).symm,Carries.refl m s,fun _ h => (h.not_ge (zero_bound _ _)).elim⟩

end
end YNext.Inside.Language
