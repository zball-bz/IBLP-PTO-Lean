import StrongUpper.Restriction

/-! The actual simultaneous recursion over all real presentations.
At every valid presentation a second, explicitly definable family
is the required restriction of the same solution. -/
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
open ThreeSort
variable {H : Channel B} {t₀ : Stage B} {z₀ : B.R}

def transition (A : Arena B) (p : Low) (ρ : ThreeSort.Env (model B)) : Claim B :=
  fun T z => interpret B ρ.n
    (ThreeSort.cons (ThreeSort.cons (ThreeSort.cons ρ.r (nextReal z)) (firstReal z)) (lastReal z))
    (ThreeSort.cons (fun i => (ρ.f i).val) (prefixAt A T (firstReal z) (nextReal z))) p

theorem transition_relative (A : Arena B) (p : Low) (ρ : ThreeSort.Env (model B)) :
    Relative (transition A p ρ) := by
  have n : GivenN (fun _ : B.O => ρ.n) := fun i => named_const (B.number (ρ.n i))
  have h : GivenR (fun _ : B.O => ρ.r) := fun i => named_const (ρ.r i).val
  have r := ((h.push (named_id _) (name_next B)).push (named_id _) (name_first B)).push
    (named_id _) (name_last B)
  refine low_relative p n r (F:=fun T z => ThreeSort.cons (fun i => (ρ.f i).val)
    (prefixAt A T (firstReal z) (nextReal z))) ?_
  rintro (_|i) g x a b
  · exact prefix_test A (s₀:=firstReal ∘ g) (d₀:=nextReal ∘ g) (h₀:=x) (Relative.query B) (RealName.subst (s₀:=firstReal) (name_first B) a)
      (RealName.subst (s₀:=nextReal) (name_next B) a) b
  exact Presented.call (ρ.f i).property b

theorem transition_step (p : Low) (ρ : ThreeSort.Env (model B)) (v : Shows A I E (stamp t₀))
    (G : (model B).F) (h : G.val=prefixAt A H I E) (x : B.R) :
    transition A p ρ (earlier H t₀) (key t₀ (payload I E x)) ↔
      p.eval (Strong.input ρ I E x G) := by
  unfold transition
  erw [read_E,read_I,read_x,previous v,←h]
  have a : ThreeSort.cons (fun i => (ρ.f i).val) G.val =
      fun i => ((Strong.input ρ I E x G).f i).val := by
    funext i;cases i <;> rfl
  rw [a]
  exact interpret_iff p (Strong.input ρ I E x G)

theorem scheme (A : Arena B) : Strong.Scheme A := by
  intro p ρ
  obtain ⟨H,h,v⟩ := (transition_relative A p ρ).solve
  let F : (model B).F := ⟨accepted A H,answer_presented A h⟩
  refine ⟨F,?_⟩
  intro I E d
  let G : (model B).F := ⟨prefixAt A H I E,prefix_presented A h I E⟩
  refine ⟨G,restricted A H I E,?_⟩
  intro x
  refine (bit_read A H I E x).trans ?_
  constructor
  · rintro ⟨t,b,k⟩
    exact (transition_step p ρ b G (H:=H) rfl x).mp ((v t _).mp k)
  intro k
  obtain ⟨a,e⟩ := shows d
  obtain ⟨t,rfl⟩ := tick e
  exact ⟨t,e,(v t _).mpr ((transition_step p ρ e G (H:=H) rfl x).mpr k)⟩

#print axioms transition_relative
#print axioms scheme
end
end GapStudy.GapNext.StrongUpper
