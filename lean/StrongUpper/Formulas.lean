import StrongUpper.Model

/-! Interpret each low formula with arbitrary parameters of all
three types. The free channel permits a history parameter that
has not yet been shown to be a family of the resulting model. -/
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

def Access (B : Scene) (F : Channel B→B.O→ℕ→B.R→Prop) :=
  ∀ i : ℕ, ∀ g x, Named g → RealName x → Relative (fun T z => F T (g z) i (x z))

theorem Access.pull {F : Channel B→B.O→ℕ→B.R→Prop} (h : Access B F) (s : Named f) :
    Access B (fun T x => F T (f x)) :=
  fun i _ x e k => h i _ x (s.compose e) k

theorem Access.fixed (ρ : ThreeSort.Env (model B)) :
    Access B (fun _ _ i => (ρ.f i).val) :=
  fun i _ _ _ w => Presented.call (ρ.f i).property w

variable {I : B.O→ℕ→B.N} {X : B.O→ℕ→B.R} {F : Channel B→B.O→ℕ→B.R→Prop}
def GivenN (I : B.O→ℕ→B.N) := ∀ i, NumName (fun z => I z i)
def GivenR (X : B.O→ℕ→B.R) := ∀ i, RealName (fun z => X z i)

theorem GivenN.push (h : GivenN I) (u : Named f) (v : NumName p) :
    GivenN (fun z => ThreeSort.cons (I (f z)) (p z)) := by
  rintro (_|i)
  · exact v
  exact (h i).compose u

theorem GivenR.push (h : GivenR X) (u : Named f) (v : RealName u₀) :
    GivenR (fun z => ThreeSort.cons (X (f z)) (u₀ z)) := by
  rintro (_|i)
  · exact v
  exact (h i).compose u

theorem low_relative (p : Low) (a : GivenN I) (b : GivenR X) (h : Access B F) :
    Relative (fun T x => interpret B (I x) (X x) (F T x) p) := by
  induction p generalizing I X F with
  | eq i j =>
    exact Relative.atom fun _ _ _ w => (equal (a i _ w) (a j _ w)).congr
      fun _ => (OldInduction.old_inj B.H).eq_iff
  | rel k i j =>
    exact Relative.atom fun _ _ x w => on_names (i:=fun z => I (x z) i)
      (j:=fun z => I (x z) j) k (a i _ w) (a j _ w)
  | mem i j => exact Relative.atom fun _ _ _ w => member (a i _ w) (b j _ w)
  | elem i j => exact h j _ _ (named_id B) (b i)
  | neg _ ih => exact (ih a b h).neg
  | and _ _ ih jh => exact (ih a b h).and (jh a b h)
  | all k p ih =>
    cases k with
    | num =>
      exact Relative.allNum (P:=fun T x i => interpret B (ThreeSort.cons (I x) i) (X x) (F T x) p)
        fun _ _ f v => ih (a.push f v) (fun i => (b i).compose f) (h.pull f)
    | real =>
      exact Relative.allReal (P:=fun T x r => interpret B (I x) (ThreeSort.cons (X x) r) (F T x) p)
        fun _ _ f v => ih (fun i => (a i).compose f) (b.push f v) (h.pull f)

theorem low_ca (B : Scene) : LowCA (model B) := by
  intro k p ρ
  have n : GivenN (fun _ : B.O => ρ.n) := fun i => named_const (B.number (ρ.n i))
  have h : GivenR (fun _ : B.O => ρ.r) := fun i => named_const (ρ.r i).val
  cases k with
  | num =>
    have e := low_relative p (n.push (named_id _) (decode_named _)) h (Access.fixed ρ)
    exact Actual.asReal (B:=B) (P:=fun i => p.eval (ρ.bind .num i))
      (e.congr fun _ z => interpret_iff p (ρ.bind .num (B.decode z)))
  | real =>
    have e := low_relative p n (h.push (named_id _) (real_named _)) (Access.fixed ρ)
    exact Actual.asFamily (B:=B) (P:=fun x => p.eval (ρ.bind .real x))
      (e.congr fun _ z => interpret_iff p (ρ.bind .real (B.name z)))

theorem arithmetic (B : Scene) : Nonempty (ThreeSort.Local.Ground (model B)) :=
  ThreeSort.Local.ground (numeric B) (ThreeSort.zero_iff.mpr (low_ca B))

#print axioms low_relative
#print axioms low_ca
#print axioms arithmetic
end
end GapStudy.GapNext.StrongUpper
