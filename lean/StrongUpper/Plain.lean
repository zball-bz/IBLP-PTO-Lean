import StrongUpper.Formulas

/-! Old-definability tests for formulas without a dynamic family
parameter. In particular this includes the entire clock test and
the actual comparison by an initial-segment isomorphism. -/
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
variable {ρ : Y→ThreeSort.Env (model B)} {r s : Y→B.R} {u₁ v₁ : Y→B.N}

def noneFamily (B : Scene) : (model B).F := ⟨_,emptyFamily B⟩

structure Simple (B : Scene) (Γ : Set (Y→B.U)) (ρ : Y→ThreeSort.Env (model B)) : Prop where
  num : ∀ i, NTerm B Γ (fun y => (ρ y).n i)
  set : ∀ i, RTerm B Γ (fun y => (ρ y).r i)
  empty : ∀ y i, (ρ y).f i=noneFamily B

theorem Simple.bindN (d : Simple B Γ ρ) (h : Map B.H Δ Γ π) {i : Z→B.N}
    (u : NTerm B Δ i) : Simple B Δ (fun z => (ρ (π z)).bind .num (i z)) := by
  refine ⟨?_,fun l => (d.set l).comp _ h,fun z => d.empty _⟩
  rintro (_|j)
  · exact u
  exact (d.num j).comp _ h

theorem Simple.bindR (d : Simple B Γ ρ) (h : Map B.H Δ Γ π) {i : Z→B.R}
    (u : RTerm B Δ i) : Simple B Δ (fun z => (ρ (π z)).bind .real (i z)) := by
  refine ⟨fun l => (d.num l).comp _ h,?_,fun z => d.empty _⟩
  rintro (_|j)
  · exact u
  exact (d.set j).comp _ h

theorem simple_test (p : Low) (h : Simple B Γ ρ) :
    Def B.H Γ (fun y => p.eval (ρ y)) := by
  induction p generalizing Y with
  | eq i j => exact (equal (h.num i) (h.num j)).congr fun _ => (OldInduction.old_inj B.H).eq_iff
  | rel k i j => exact on_names k (h.num i) (h.num j)
  | mem i j => exact member (h.num i) (h.set j)
  | elem i j => exact (Def.constProp B.H False).congr fun y => by rw [Low.eval,h.empty];rfl
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | all k p ih =>
    cases k with
    | num =>
      exact each_num (P:=fun y i => p.eval ((ρ y).bind .num i))
        fun _ l _ t => ih (h.bindN l t)
    | real =>
      exact each_real (P:=fun y x => p.eval ((ρ y).bind .real x))
        fun _ l _ t => ih (h.bindR l t)

abbrev Arena (B : Scene) := ThreeSort.Local.Ground (model B)
variable (A : Arena B) {a b c d : Y→B.R}

def fourEnv (I E J L : B.R) : ThreeSort.Env (model B) :=
  ⟨ThreeSort.cons (ThreeSort.cons (fun _ => A.zero) A.one) A.zero,
    ThreeSort.cons (ThreeSort.cons (ThreeSort.cons (fun _ => L) J) E) I,
    fun _ => noneFamily B⟩

theorem quartet (u : RTerm B Γ a) (v : RTerm B Γ b) (w : RTerm B Γ c) (x : RTerm B Γ d) :
    Simple B Γ (fun y => fourEnv A (a y) (b y) (c y) (d y)) := by
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · intro i
    exact object_const (B.number (ThreeSort.cons (ThreeSort.cons (fun _ => A.zero) A.one) A.zero i))
  rintro (_|(_|(_|i)))
  · exact u
  · exact v
  · exact w
  exact x

theorem clock_test (u : RTerm B Γ a) (v : RTerm B Γ b) :
    Def B.H Γ (fun y => Weak.Clock A (a y) (b y)) :=
  (simple_test Weak.Syntax.clock (quartet A u v u v)).congr fun _ => Weak.Syntax.clock_eval A _

theorem cut_test (u : RTerm B Γ a) (v : RTerm B Γ b) (w : RTerm B Γ c) (x : RTerm B Γ d) :
    Def B.H Γ (fun y => Strong.Cut A (a y) (b y) (c y) (d y)) :=
  (simple_test (Strong.Syntax.cut 0 1 2 3) (quartet A u v w x)).congr
    fun _ => Strong.Syntax.cut_eval A _ _ _ _ _

theorem address_test (u : RTerm B Γ a) (v : RTerm B Γ b) (w : RTerm B Γ c) (x : RTerm B Γ d) :
    Def B.H Γ (fun y => Strong.address A (a y) (b y) (c y)=d y) :=
  (simple_test (Strong.Syntax.label 0 1 2 3) (quartet A u v w x)).congr
    fun _ => Strong.Syntax.label_eval A _ _ _ _ _ rfl rfl

#print axioms clock_test
#print axioms cut_test
#print axioms address_test
end
end GapStudy.GapNext.StrongUpper
