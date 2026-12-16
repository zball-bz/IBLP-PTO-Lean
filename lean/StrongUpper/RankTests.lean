import StrongUpper.Rank

/-! The old ranking certificate is itself a bounded local test.
Its output is an object argument usable by a recursive call. -/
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
variable {A : Arena B} {I E J₀ L : B.R} {h g p : B.O} {i₀ j₀ : B.N}
variable {s q : Y→B.R} {a₀ b₀ : Y→B.N} (A₀ : Arena B)

theorem rank_term (a : Object B Γ x) (v : NTerm B Γ a₀) :
    Object B Γ (fun z => rank (x z) (a₀ z)) := code_at a v

theorem ranks_test (u : RTerm B Γ s) (v : RTerm B Γ q) (w : Object B Γ x) :
    Def B.H Γ (fun y => Ranks A₀ (s y) (q y) (x y)) := by
  refine each_num ?_
  intro Z Δ π a i r
  refine (member r (u.comp _ a)).imp (allObj ?_)
  intro J Θ ρ b z c
  have f := a.trans b
  refine (member c (code_at (w.comp _ f) (r.comp _ b))).iff (on_num ?_)
  intro H Ω σ l j t
  let L := f.trans l
  have e := before_test A₀ (r:=q ∘ π ∘ ρ ∘ σ)
    (v₁:=i ∘ ρ ∘ σ) (v.comp _ L) t (r.comp _ (b.trans l))
  exact (member t (u.comp _ L)).and (e.and
    (equal (code_at (w.comp _ L) t) (c.comp _ l)))

theorem range_test (u : RTerm B Γ s) (v : Object B Γ x) (w : Object B Γ y) :
    Def B.H Γ (fun z => Range (s z) (x z) (y z)) := by
  refine allObj ?_
  intro Z Δ π a r h
  refine (member h (w.comp _ a)).iff (on_num ?_)
  intro J Θ ρ b i t
  have f := a.trans b
  exact (member t (u.comp _ f)).and (equal (code_at (v.comp _ f) t) (h.comp _ b))

theorem shows_test (u : RTerm B Γ s) (v : RTerm B Γ q) (w : Object B Γ x) :
    Def B.H Γ (fun y => Shows A₀ (s y) (q y) (x y)) := by
  refine (clock_test A₀ u v).and (exObj ?_)
  intro Z Δ π l g e
  have k : RTerm B Δ (s ∘ π) := u.comp _ l
  exact (ranks_test A₀ (q:=q ∘ π) k (v.comp _ l) e).and (range_test k e (w.comp _ l))

theorem hits_test {c i j : Y→B.N} {f : Y→B.R}
    (u : RTerm B Γ s) (v : RTerm B Γ q) (g : RTerm B Γ f)
    (h : NTerm B Γ c) (a : NTerm B Γ i) (b : NTerm B Γ j) :
    Def B.H Γ (fun y => Strong.Hits A₀ (s y) (q y) (f y) (c y) (i y) (j y)) :=
  (member b u).and ((before_test A₀ v b h).and (before_test A₀ g a b))

#print axioms shows_test
#print axioms hits_test
end
end GapStudy.GapNext.StrongUpper
