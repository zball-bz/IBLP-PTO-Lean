import YNext.GameTraverse

/-! The invariant for the growing case fixes the upper time at
the centre, and remembers a clear prefix immediately before its
last member. -/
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


def Warm (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B)
    (U : Moment B (m+1)) (d : B.O) :=
  ∃ s r, Clear T R s ∧ Cap δ m s r ∧ Joins δ m s r d ∧
    slot B.A (sheet s) (center B.A r)=0 ∧ placeAt δ m s (center B.A r)=U

theorem Warm.internal (z₀ : Game T R) (δ : Hull.Gate B) (U : Moment B (m+1)) :
    Internal (Warm T R δ U) := by
  apply z₀.internal
  intro Y Γ u p h
  unfold Warm
  game_form

theorem Warm.good (z₀ : Game T R) (l₀ : Locked T R δ) (v : Warm T R δ U d) :
    Good T d := by
  obtain ⟨_,_,a,b,h,_,_⟩ := v
  exact h.good b.1 a z₀ l₀

theorem Cap.earlier (a : Clear T R s) (z₀ : Game T R) (l₀ : Locked T R δ)
    (ih : ∀ V, V<U → Heating T R δ V) (v : Cap δ m s r)
    (p : placeAt δ m s (center B.A r)<U) :
    ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,b⟩ := v.install a.1
  refine ⟨d,b,?_⟩
  by_cases h : slot B.A (sheet s) (center B.A r)=0
  · exact ih _ p s r d a v b h rfl
  exact v.cold a z₀ l₀ h b

structure Native (T : Case.Table B) (R : Table B (m+1)) (δ : Hull.Gate B)
    (s : B.O) (r k : B.N) (g f : B.O) : Prop where
  lawful : Lawful m s
  cap : Cap δ m s r
  got : Got T R s k g f
  grown : Growth B.A (sheet s) r k (sheet f)

#print axioms Cap.earlier
end
end YNext.Inside.Language
